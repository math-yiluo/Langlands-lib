import Langlands.Endoscopy.EllipticSL2.TraceCompatibility
import Langlands.Endoscopy.EllipticSL2.CharacterSeparation

/-! # Transporting character integrals between quadratic presentations -/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F]

section Change

variable {d e : F} [Fact (¬ IsSquare d)] [Fact (¬ IsSquare e)]

/-- The topological group isomorphism induced by replacing the quadratic generator. -/
def generatorEquiv (r : Fˣ) (h : d = e * (r : F) ^ 2) : Torus d ≃ₜ* Torus e := by
  have h' : e = d * (↑r⁻¹ : F) ^ 2 := by rw [h, mul_assoc, ← mul_pow, Units.mul_inv]; simp
  let E : Torus d ≃* Torus e :=
    { changeGeneratorTorus r h with
      invFun := changeGeneratorTorus r⁻¹ h'
      left_inv := by
        intro z
        apply Subtype.ext
        apply Units.ext
        exact QuadraticAlgebra.ext rfl (by simp)
      right_inv := by
        intro z
        apply Subtype.ext
        apply Units.ext
        exact QuadraticAlgebra.ext rfl (by simp) }
  have hc : Continuous (changeGenerator r h) :=
    IsModuleTopology.continuous_of_linearMap (changeGenerator r h).toLinearMap
  have he : Continuous E := by
    rw [(torus_val_isClosedEmbedding e).isInducing.continuous_iff, Units.continuous_iff]
    exact ⟨hc.comp (Units.continuous_val.comp (torus_val_continuous d)),
      hc.comp (Units.continuous_coe_inv.comp (torus_val_continuous d))⟩
  exact { toMulEquiv := E
          continuous_toFun := he
          continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E.toEquiv) he }

theorem generatorEquiv_apply (r : Fˣ) (h : d = e * (r : F) ^ 2) (z : Torus d) :
    generatorEquiv r h z = changeGeneratorTorus r h z := rfl

omit [Fact (¬ IsSquare d)] [Fact (¬ IsSquare e)] [ProperSpace F] in
private theorem generator_of_sameTrace [CharZero F] {z : Torus d} {w : Torus e}
    (hz : z.val.val.im ≠ 0) (hw : w.val.val.im ≠ 0) (ht : torusTrace z = torusTrace w) :
    ∃ (r : Fˣ) (h : d = e * (r : F) ^ 2), changeGeneratorTorus r h z = w := by
  rw [torusTrace, torusTrace, trace_embed, trace_embed] at ht
  have hr := mul_left_cancel₀ two_ne_zero ht
  have h := norm_one z
  have h' := norm_one w
  rw [QuadraticAlgebra.norm_def,hr] at h
  rw [QuadraticAlgebra.norm_def] at h'
  let r := Units.mk0 (w.val.val.im / z.val.val.im) (div_ne_zero hw hz)
  have hd : d = e * (r : F) ^ 2 := by
    dsimp [r]
    field_simp
    linear_combination h' - h
  exact ⟨r,hd,Subtype.ext (Units.ext (QuadraticAlgebra.ext hr (div_mul_cancel₀ _ hz)))⟩

/-- Transport a character along the change of generator by precomposing with its inverse. -/
def generatorCharacter (r : Fˣ) (h : d = e * (r : F) ^ 2) (θ : Torus d →ₜ* ℂˣ) :
    Torus e →ₜ* ℂˣ :=
  ⟨θ.toMonoidHom.comp (generatorEquiv r h).symm.toMulEquiv.toMonoidHom,
    θ.continuous.comp (generatorEquiv r h).symm.continuous⟩

@[simp] theorem generatorCharacter_apply (r : Fˣ) (h : d = e * (r : F) ^ 2)
    (θ : Torus d →ₜ* ℂˣ) (z : Torus d) :
    generatorCharacter r h θ (generatorEquiv r h z) = θ z := by
  change θ ((generatorEquiv r h).symm (generatorEquiv r h z)) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

variable [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
  [MeasurableSpace (Torus e)] [BorelSpace (Torus e)]
  (dt : Measure (Torus d)) (de : Measure (Torus e)) [dt.IsHaarMeasure] [de.IsHaarMeasure]

theorem integral_generatorEquiv (r : Fˣ) (h : d = e * (r : F) ^ 2) (g : Torus e → ℂ) :
    (de.real Set.univ : ℂ) * (∫ z, g (generatorEquiv r h z) ∂dt) =
      (dt.real Set.univ : ℂ) * ∫ w, g w ∂de := by
  let E := generatorEquiv r h
  let ν := dt.map E
  have hp : MeasurePreserving E dt ν := ⟨E.continuous.measurable,rfl⟩
  let _ : ν.IsHaarMeasure := E.isHaarMeasure_map dt
  let k : ℂ := ((Measure.haarScalarFactor ν de : ℝ) : ℂ)
  have hi (u : Torus e → ℂ) : (∫ z, u (E z) ∂dt) = k * ∫ w, u w ∂de := by
    rw [hp.integral_comp E.toHomeomorph.toMeasurableEquiv.measurableEmbedding,
      Measure.isMulInvariant_eq_smul_of_compactSpace ν de, integral_smul_nnreal_measure]
    rfl
  have hv : (dt.real Set.univ : ℂ) = k * (de.real Set.univ : ℂ) := by
    simpa [Complex.real_smul] using hi (fun _ => 1)
  rw [hi g, hv]
  ring

theorem characterIntegral_generatorEquiv (r : Fˣ) (h : d = e * (r : F) ^ 2)
    (g : Torus e → ℂ) (L : ℂ) (t : Fˣ) (θ : Torus d →ₜ* ℂˣ) :
    characterIntegral dt (fun z => traceScalar de L t * g (generatorEquiv r h z)) θ =
      (dt.real Set.univ : ℂ) *
        (characterIntegral de g (generatorCharacter r h θ) / (normWeight e (t : F) * L)) := by
  have hi := integral_generatorEquiv dt de r h (fun w => g w * (generatorCharacter r h θ w : ℂ))
  simp only [generatorCharacter_apply] at hi
  unfold characterIntegral
  simp_rw [mul_assoc, integral_const_mul]
  rw [traceScalar, div_mul_eq_mul_div, hi, mul_div_assoc]

end Change

variable {ι : Type*} (d : ι → F) [∀ i, Fact (¬ IsSquare (d i))] (L : ι → ℂ) (t : ι → Fˣ)

/-- Compatibility on the character side, independent of torus measures. -/
def GeneratorCompatible (c : ∀ i, (Torus (d i) →ₜ* ℂˣ) → ℂ) : Prop :=
  ∀ i j (r : Fˣ) (h : d i = d j * (r : F) ^ 2) (θ : Torus (d i) →ₜ* ℂˣ),
    c i θ / (normWeight (d i) (t i : F) * L i) =
      c j (generatorCharacter r h θ) / (normWeight (d j) (t j : F) * L j)

variable [CharZero F] [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure]

theorem traceCompatible_iff_generatorCompatible (hs : ∀ i, CharactersSeparate (Torus (d i)))
    {g : ∀ i, Torus (d i) → ℂ} (hg : ∀ i, Continuous (g i)) :
    TraceCompatible d dt L t g ↔ GeneratorCompatible d L t (fun i => characterIntegral (dt i) (g i)) := by
  have iff (i j : ι) (r : Fˣ) (h : d i = d j * (r : F) ^ 2) :
      (fun z => traceScalar (dt i) (L i) (t i) * g i z) =
        (fun z => traceScalar (dt j) (L j) (t j) * g j (generatorEquiv r h z)) ↔
      ∀ θ, characterIntegral (dt i) (g i) θ / (normWeight (d i) (t i : F) * L i) =
        characterIntegral (dt j) (g j) (generatorCharacter r h θ) /
          (normWeight (d j) (t j : F) * L j) := by
    have hv : ((dt i).real Set.univ : ℂ) ≠ 0 := by
      exact_mod_cast (measureReal_univ_pos (μ := dt i)).ne'
    have hi (θ : Torus (d i) →ₜ* ℂˣ) :
        characterIntegral (dt i) (fun z => traceScalar (dt i) (L i) (t i) * g i z) θ =
          ((dt i).real Set.univ : ℂ) *
            (characterIntegral (dt i) (g i) θ / (normWeight (d i) (t i : F) * L i)) := by
      unfold characterIntegral
      simp_rw [mul_assoc, integral_const_mul]
      rw [traceScalar, div_mul_eq_mul_div, mul_div_assoc]
    constructor
    · intro he θ
      apply mul_left_cancel₀ hv
      rw [← hi θ, he, characterIntegral_generatorEquiv]
    · intro he
      apply eq_of_characterIntegral_eq (dt i) (hs i) (continuous_const.mul (hg i))
        (continuous_const.mul ((hg j).comp (generatorEquiv r h).continuous))
      funext θ
      exact (hi θ).trans
        ((congrArg (fun x : ℂ => ((dt i).real Set.univ : ℂ) * x) (he θ)).trans
          (characterIntegral_generatorEquiv (dt i) (dt j) r h (g j) (L j) (t j) θ).symm)
  constructor
  · intro ht i j r h
    apply (iff i j r h).mp
    refine eq_of_eqOn_regular (continuous_const.mul (hg i))
      (continuous_const.mul ((hg j).comp (generatorEquiv r h).continuous)) fun z hz => ?_
    exact ht i j z (changeGeneratorTorus r h z) hz (mul_ne_zero r.ne_zero hz)
      (torusTrace_changeGenerator r h z).symm
  · intro hc i j z w hz hw ht
    obtain ⟨r,h,rfl⟩ := generator_of_sameTrace hz hw ht
    exact congrFun ((iff i j r h).mpr (hc i j r h)) z

end Langlands.Endoscopy.EllipticSL2
