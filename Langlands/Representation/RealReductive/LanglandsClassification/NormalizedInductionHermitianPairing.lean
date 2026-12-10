import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.InductionBasicStatement
import Langlands.Representation.RealReductive.InductionCompactPicture
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonStatement

/-!
# Hermitian pairing of normalized induced representations

The compact inner product pairs exponents `ν` and `-conj ν`.
The inducing factors for the two parameters cancel against each other
relative to the unitary induction at zero.
-/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace ComplexConjugate

namespace Langlands.RealReductive

open Langlands.Archimedean MeasureTheory

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

namespace ParabolicPair

variable {P : ParabolicPair R}

/-- The parameter of the conjugate dual is the negative of the conjugate parameter. -/
def hermitianDualExponent (ν : P.ComplexDual) : P.ComplexDual :=
  -(Complex.conjCLE.toLinearMap.comp ν)

@[simp]
theorem hermitianDualExponent_apply (ν : P.ComplexDual) (H : P.splitPart) :
    P.hermitianDualExponent ν H = -conj (ν H) :=
  rfl

variable (P) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)

private theorem action_compact_coe (ν : P.ComplexDual) (k : R.maximalCompact)
    (x : (P.normalizedInduction σ ν).Space) :
    Subtype.val ((P.normalizedInduction σ ν).action (k : G) x) =
      Lp.compMeasurePreserving (k⁻¹ * ·) (measurePreserving_mul_left R.maximalCompactHaar k⁻¹)
        (Subtype.val x) := by
  let π := P.normalizedInduction σ ν
  let h := measurePreserving_mul_left R.maximalCompactHaar k⁻¹
  let T := Lp.compMeasurePreservingₗᵢ ℂ (E := σ.Space) (p := 2) (k⁻¹ * ·) h
  have hAction : (fun x : π.Space => Subtype.val (π.action (k : G) x)) =
      fun x : π.Space => T (Subtype.val x) := by
    refine (P.denseRange_normalizedInductionEmbed σ ν).equalizer
      (continuous_subtype_val.comp (π.action (k : G)).continuous)
      (T.continuous.comp continuous_subtype_val) ?_
    funext F
    change Subtype.val (π.action (k : G) (P.normalizedInductionEmbed σ ν F)) =
      T (P.normalizedInductionRestrict σ ν F)
    rw [P.normalizedInduction_action_embed]
    apply Lp.ext
    refine (P.coeFn_normalizedInductionRestrict σ ν _).trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving
      (P.normalizedInductionRestrict σ ν F) h).symm
    filter_upwards [h.quasiMeasurePreserving.ae_eq_comp
      (P.coeFn_normalizedInductionRestrict σ ν F)] with j hj
    exact hj.symm
  exact congr_fun hAction x

private def parameterIsometry (ν ν' : P.ComplexDual) :
    (P.normalizedInduction σ ν).Space ≃ₗᵢ[ℂ] (P.normalizedInduction σ ν').Space :=
  LinearIsometryEquiv.ofEq _ _ (P.normalizedInductionSpace_eq σ ν ν')

private theorem parameterIsometry_compact (ν ν' : P.ComplexDual) (k : R.maximalCompact)
    (x : (P.normalizedInduction σ ν).Space) :
    P.parameterIsometry σ ν ν' ((P.normalizedInduction σ ν).action (k : G) x) =
      (P.normalizedInduction σ ν').action (k : G) (P.parameterIsometry σ ν ν' x) := by
  apply Subtype.ext
  change Subtype.val ((P.normalizedInduction σ ν).action (k : G) x) =
    Subtype.val ((P.normalizedInduction σ ν').action (k : G) (P.parameterIsometry σ ν ν' x))
  rw [P.action_compact_coe σ ν, P.action_compact_coe σ ν']
  rfl

private theorem parameterIsometry_harishChandra (ν ν' : P.ComplexDual)
    (hadm : IsAdmissibleLC (P.normalizedInduction σ ν').action R.maximalCompact)
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    P.parameterIsometry σ ν ν' x.val ∈ harishChandraSpace R (P.normalizedInduction σ ν').toFrechet := by
  rw [harishChandraSpace_eq_kFiniteVectors R _ hadm]
  let e := P.parameterIsometry σ ν ν'
  let S := Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
    (P.normalizedInduction σ ν).action (k : G) x.val)
  let : FiniteDimensional ℂ S := x.property.1
  have hRange : Set.range (fun k : R.maximalCompact =>
      (P.normalizedInduction σ ν').action (k : G) (e x.val)) =
      e '' (Set.range (fun k : R.maximalCompact =>
        (P.normalizedInduction σ ν).action (k : G) x.val)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun k => (P.parameterIsometry_compact σ ν ν' k x.val).symm)
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun k : R.maximalCompact =>
    (P.normalizedInduction σ ν').action (k : G) (e x.val))))
  rw [hRange]
  change FiniteDimensional ℂ (Submodule.span ℂ (e.toLinearMap '' _))
  rw [← Submodule.map_span]
  infer_instance

private theorem restrict_eq_of_embed_coe_eq {ν ν' : P.ComplexDual}
    (F : P.normalizedInductionSmooth σ ν) (F' : P.normalizedInductionSmooth σ ν')
    (h : (P.normalizedInductionEmbed σ ν F : Lp σ.Space 2 R.maximalCompactHaar) =
      (P.normalizedInductionEmbed σ ν' F' : Lp σ.Space 2 R.maximalCompactHaar)) :
    ∀ k : R.maximalCompact, F.val k = F'.val k := by
  change P.normalizedInductionRestrict σ ν F = P.normalizedInductionRestrict σ ν' F' at h
  have hAE : (fun k : R.maximalCompact => F.val k) =ᵐ[R.maximalCompactHaar]
      fun k : R.maximalCompact => F'.val k :=
    (P.coeFn_normalizedInductionRestrict σ ν F).symm.trans
      (h.symm ▸ P.coeFn_normalizedInductionRestrict σ ν' F')
  exact congr_fun (Measure.eq_of_ae_eq hAE
    ((P.continuous_of_mem_normalizedInductionSmooth F.property).comp continuous_subtype_val)
    ((P.continuous_of_mem_normalizedInductionSmooth F'.property).comp continuous_subtype_val))

private theorem inner_inducing_dual (ν : P.ComplexDual) (s : P.inducingSubgroup)
    (x y : σ.Space) :
    ⟪P.inducingRep σ ν s x, P.inducingRep σ (P.hermitianDualExponent ν) s y⟫_ℂ =
      ⟪P.inducingRep σ 0 s x, P.inducingRep σ 0 s y⟫_ℂ := by
  let H := P.splitCoord (P.inducingLevi s)
  let m := P.zeroLeviPart (P.inducingLevi s)
  simp only [P.inducingRep_apply, smul_apply, inner_smul_left, inner_smul_right,
    ← Complex.exp_conj, map_add, Complex.conj_ofReal, P.hermitianDualExponent_apply]
  change Complex.exp (-conj (ν H) + (P.rho H : ℂ)) *
      (Complex.exp (conj (ν H) + (P.rho H : ℂ)) * ⟪σ.action m x, σ.action m y⟫_ℂ) =
    Complex.exp (0 + (P.rho H : ℂ)) *
      (Complex.exp (conj (0 : ℂ) + (P.rho H : ℂ)) * ⟪σ.action m x, σ.action m y⟫_ℂ)
  rw [map_zero, zero_add]
  rw [← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private theorem inner_translate_sections (ν : P.ComplexDual)
    (F : P.normalizedInductionSmooth σ ν)
    (J : P.normalizedInductionSmooth σ (P.hermitianDualExponent ν))
    (F₀ J₀ : P.normalizedInductionSmooth σ 0)
    (hF : ∀ k : R.maximalCompact, F.val k = F₀.val k)
    (hJ : ∀ k : R.maximalCompact, J.val k = J₀.val k)
    (g : G) :
    ⟪F.val g, J.val g⟫_ℂ = ⟪F₀.val g, J₀.val g⟫_ℂ := by
  obtain ⟨k, s, rfl⟩ := P.exists_compact_mul_inducing g
  rw [P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F.property,
    P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ (P.hermitianDualExponent ν) J.property,
    P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ 0 F₀.property,
    P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ 0 J₀.property, hF k, hJ k]
  exact P.inner_inducing_dual σ ν s⁻¹ _ _

private theorem inner_restrict_sections {ν ν' : P.ComplexDual}
    (F : P.normalizedInductionSmooth σ ν) (J : P.normalizedInductionSmooth σ ν') :
    ⟪P.normalizedInductionRestrict σ ν F, P.normalizedInductionRestrict σ ν' J⟫_ℂ =
      ∫ k : R.maximalCompact, ⟪F.val k, J.val k⟫_ℂ ∂R.maximalCompactHaar := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [P.coeFn_normalizedInductionRestrict σ ν F,
    P.coeFn_normalizedInductionRestrict σ ν' J] with k hkF hkJ
  rw [hkF, hkJ]

end ParabolicPair

/-- Normalized induction at `ν` and at `-conj ν` is paired by the compact inner product. -/
def NormalizedInductionHermitianPairingStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  InductionBasicStatement.{u, v, w} → NormalizedInductionSmoothComparisonStatement.{u, v, w} →
  R.IsInnerType →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    σ.IsUnitary → σ.IsIrreducible →
    let π := P.normalizedInduction σ ν
    let τ := P.normalizedInduction σ (P.hermitianDualExponent ν)
    ∃ e : π.Space ≃ₗᵢ[ℂ] τ.Space, ∀ g x y,
      ⟪e (π.action g x), τ.action g y⟫_ℂ = ⟪e x, y⟫_ℂ

theorem normalizedInductionHermitianPairing : NormalizedInductionHermitianPairingStatement.{u, v, w} R := by
  intro hBasic hSmooth hR P σ ν hUnitary hIrred
  let η := P.hermitianDualExponent ν
  let π := P.normalizedInduction σ ν
  let τ := P.normalizedInduction σ η
  let π₀ := P.normalizedInduction σ 0
  let e := P.parameterIsometry σ ν η
  let e₀ := P.parameterIsometry σ ν 0
  let e₀' := P.parameterIsometry σ η 0
  have hUnitary₀ : π₀.IsUnitary := (hBasic 𝔸 G R P hR).1 σ 0 hUnitary (by intro H; rfl)
  have hadm₀ : IsAdmissibleLC π₀.action R.maximalCompact := by
    obtain ⟨_, hA⟩ := (hBasic 𝔸 G R P hR).2.2 σ hUnitary hIrred
    exact (hA 0).1
  obtain ⟨rep, hRep, _, _⟩ := hSmooth 𝔸 G R P σ ν
  obtain ⟨rep', hRep', _, _⟩ := hSmooth 𝔸 G R P σ η
  obtain ⟨rep₀, hRep₀, _, _⟩ := hSmooth 𝔸 G R P σ 0
  refine ⟨e, fun g => ?_⟩
  have hPair (x : harishChandraSpace R π.toFrechet) (y : harishChandraSpace R τ.toFrechet) :
      ⟪e (π.action g x.val), τ.action g y.val⟫_ℂ = ⟪e x.val, y.val⟫_ℂ := by
    let x₀ : harishChandraSpace R π₀.toFrechet :=
      ⟨e₀ x.val, P.parameterIsometry_harishChandra σ ν 0 hadm₀ x⟩
    let y₀ : harishChandraSpace R π₀.toFrechet :=
      ⟨e₀' y.val, P.parameterIsometry_harishChandra σ η 0 hadm₀ y⟩
    have hF := P.restrict_eq_of_embed_coe_eq σ (rep x) (rep₀ x₀) (by rw [hRep, hRep₀]; rfl)
    have hJ := P.restrict_eq_of_embed_coe_eq σ (rep' y) (rep₀ y₀) (by rw [hRep', hRep₀]; rfl)
    have hInner₀ :
        ⟪π₀.action g (P.normalizedInductionEmbed σ 0 (rep₀ x₀)),
          π₀.action g (P.normalizedInductionEmbed σ 0 (rep₀ y₀))⟫_ℂ = ⟪e x.val, y.val⟫_ℂ := by
      rw [hRep₀, hRep₀]
      exact hUnitary₀ g x₀.val y₀.val
    rw [P.normalizedInduction_action_embed, P.normalizedInduction_action_embed] at hInner₀
    change ⟪P.normalizedInductionRestrict σ 0 (P.normalizedInductionTranslation σ 0 g (rep₀ x₀)),
        P.normalizedInductionRestrict σ 0 (P.normalizedInductionTranslation σ 0 g (rep₀ y₀))⟫_ℂ =
          ⟪e x.val, y.val⟫_ℂ at hInner₀
    rw [P.inner_restrict_sections σ] at hInner₀
    have hGoal :
        ⟪e (π.action g (P.normalizedInductionEmbed σ ν (rep x))),
          τ.action g (P.normalizedInductionEmbed σ η (rep' y))⟫_ℂ = ⟪e x.val, y.val⟫_ℂ := by
      rw [P.normalizedInduction_action_embed, P.normalizedInduction_action_embed]
      change ⟪P.normalizedInductionRestrict σ ν (P.normalizedInductionTranslation σ ν g (rep x)),
          P.normalizedInductionRestrict σ η (P.normalizedInductionTranslation σ η g (rep' y))⟫_ℂ =
            ⟪e x.val, y.val⟫_ℂ
      rw [P.inner_restrict_sections σ, ← hInner₀]
      exact integral_congr_ae (Filter.Eventually.of_forall fun k =>
        P.inner_translate_sections σ ν (rep x) (rep' y) (rep₀ x₀) (rep₀ y₀) hF hJ (g⁻¹ * (k : G)))
    simpa only [hRep, hRep'] using hGoal
  have hX : DenseRange (fun x : harishChandraSpace R π.toFrechet => x.val) := by
    change Dense (Set.range (Subtype.val : harishChandraSpace R π.toFrechet → π.Space))
    rw [Subtype.range_val]
    exact dense_harishChandraSpace R π.toFrechet
  have hY : DenseRange (fun y : harishChandraSpace R τ.toFrechet => y.val) := by
    change Dense (Set.range (Subtype.val : harishChandraSpace R τ.toFrechet → τ.Space))
    rw [Subtype.range_val]
    exact dense_harishChandraSpace R τ.toFrechet
  have hEq : (fun z : π.Space × τ.Space => ⟪e (π.action g z.1), τ.action g z.2⟫_ℂ) =
      fun z => ⟪e z.1, z.2⟫_ℂ := by
    refine (hX.prodMap hY).equalizer
      ((e.continuous.comp ((π.action g).continuous.comp continuous_fst)).inner
        ((τ.action g).continuous.comp continuous_snd))
      ((e.continuous.comp continuous_fst).inner continuous_snd) ?_
    funext z
    exact hPair z.1 z.2
  exact fun x y => congr_fun hEq (x, y)

end Langlands.RealReductive
