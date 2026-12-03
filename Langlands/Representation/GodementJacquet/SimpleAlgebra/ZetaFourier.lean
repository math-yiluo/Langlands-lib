import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaRationality
import Langlands.HarmonicAnalysis.UnitConjugation.PairingHaar
import Langlands.HarmonicAnalysis.Bicharacter.SelfDualMeasure

/-! # Reduced trace Fourier transform on a simple algebra -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Langlands.Automorphic.DivisionHeckeClass Langlands.HarmonicAnalysis
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped NNReal

universe u

section Trace

variable {K B : Type*} [Field K] [Ring B] [Algebra K B] {n : ℕ}

/-- The pairing in the simple algebra zeta transform, scaled from the regular trace form. -/
def reducedTracePairing (n : ℕ) : LinearMap.BilinForm K B :=
  (n : K)⁻¹ • traceFormPairing K B

@[simp] theorem reducedTracePairing_apply (x y : B) :
    reducedTracePairing (K := K) n x y = reducedTraceOf n (x * y) := rfl

/-- The regular trace divided by the degree is cyclic for products. -/
theorem reducedTraceOf_mul_comm (x y : B) :
    reducedTraceOf (F := K) n (x * y) = reducedTraceOf n (y * x) := by
  change (n : K)⁻¹ * traceFormPairing K B x y = _
  rw [traceFormPairing_comm]
  rfl

variable [CharZero K] [FiniteDimensional K B] [IsSemisimpleRing B]

/-- The scaled trace pairing is symmetric, nondegenerate and invariant under conjugation. -/
theorem reducedTracePairing_isInvariant (hn : 0 < n) :
    IsInvariantPairing (reducedTracePairing (K := K) (B := B) n) := by
  have hn' : (n : K)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have h := isInvariantPairing_traceFormPairing (F := K) (A := B)
  refine ⟨⟨reducedTraceOf_mul_comm⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    exact h.nondegenerate.1 x (fun y => (mul_eq_zero.mp (hx y)).resolve_left hn')
  · intro y hy
    exact h.nondegenerate.2 y (fun x => (mul_eq_zero.mp (hy x)).resolve_left hn')
  · intro g x y
    change (n : K)⁻¹ * traceFormPairing K B ((g : B) * x * (g⁻¹ : Bˣ).val)
      ((g : B) * y * (g⁻¹ : Bˣ).val) = (n : K)⁻¹ * traceFormPairing K B x y
    rw [h.conj_invariant]

variable [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [TopologicalSpace B] [IsModuleTopology K B] [MeasurableSpace B] [BorelSpace B]

/-- The reduced trace Fourier transform maps actual Schwartz–Bruhat functions to themselves. -/
def simpleFourierSBOfDegree (ψ : UnitaryAdditiveCharacter K) (hn : 0 < n) (ν : AdditiveHaarMeasure B) :
    SchwartzBruhat B →ₗ[ℂ] SchwartzBruhat B :=
  let h := reducedTracePairing_isInvariant (K := K) (B := B) hn
  pairingFourierSB ψ h.isSymm h.nondegenerate ν

/-- The Schwartz–Bruhat transform uses exactly the published integral and measure. -/
theorem simpleFourierSBOfDegree_apply (ψ : UnitaryAdditiveCharacter K) (hn : 0 < n)
    (ν : AdditiveHaarMeasure B) (Φ : SchwartzBruhat B) (x : B) :
    simpleFourierSBOfDegree ψ hn ν Φ x = simpleFourier ψ n ν.measure Φ x := by
  rw [simpleFourierSBOfDegree, pairingFourierSB_apply, simpleFourier]
  simp only [reducedTracePairing_apply, mul_comm]
  rfl

/-- Applying the Fourier transform twice gives reflection times a nonzero constant,
so the transform with an arbitrary additive Haar measure is surjective. -/
theorem simpleFourierSBOfDegree_surjective (ψ : UnitaryAdditiveCharacter K) (hn : 0 < n)
    (ν : AdditiveHaarMeasure B) : Function.Surjective (simpleFourierSBOfDegree ψ hn ν) := by
  have := IsModuleTopology.isTopologicalAddGroup K B
  have : T2Space B := t2Space_of_finiteDimensional K B
  have : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional K B
  have : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional K B
  have : CompactOpenExhaustion B := compactOpenExhaustion_of_finiteDimensional K B
  let β := reducedTracePairing (K := K) (B := B) n
  have hβ : IsInvariantPairing β := reducedTracePairing_isInvariant hn
  let e := pairingCharacter ψ β
  have he : IsSelfDualBicharacter e := isSelfDualBicharacter_pairingCharacter ψ
    hβ.isSymm hβ.nondegenerate
  let c : ℂ := bicharacterFourierConstant ν.measure e
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (bicharacterFourierConstant_pos ν.measure e).ne'
  intro Φ
  let Ψ := Hecke.TestFunction.pullback (Homeomorph.neg B) Φ
  refine ⟨c⁻¹ • simpleFourierSBOfDegree ψ hn ν Ψ, ?_⟩
  rw [map_smul]
  ext x
  have hf : simpleFourierSBOfDegree ψ hn ν (simpleFourierSBOfDegree ψ hn ν Ψ) x = c * Ψ (-x) := by
    change bicharacterFourier ν.measure e (bicharacterFourier ν.measure e Ψ) x = _
    exact bicharacterFourier_bicharacterFourier_eq he ν.measure
      ⟨Ψ.locallyConstant, Ψ.hasCompactSupport⟩ x
  change c⁻¹ * simpleFourierSBOfDegree ψ hn ν (simpleFourierSBOfDegree ψ hn ν Ψ) x = Φ x
  rw [hf, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  simp [Ψ]

/-- Bilinear exchange of the Fourier transform, in the same measure on both sides. -/
theorem integral_simpleFourier_mul_exchange (ψ : UnitaryAdditiveCharacter K) (hn : 0 < n)
    (ν : AdditiveHaarMeasure B) (Φ Ψ : SchwartzBruhat B) :
    (∫ y, simpleFourier ψ n ν.measure Φ y * Ψ y ∂ν.measure) =
      ∫ x, Φ x * simpleFourier ψ n ν.measure Ψ x ∂ν.measure := by
  have := IsModuleTopology.isTopologicalAddGroup K B
  have : T2Space B := t2Space_of_finiteDimensional K B
  have : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional K B
  have : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional K B
  let β := reducedTracePairing (K := K) (B := B) n
  have hβ : IsInvariantPairing β := reducedTracePairing_isInvariant hn
  have he := isSelfDualBicharacter_pairingCharacter ψ hβ.isSymm hβ.nondegenerate
  let F₀ (p : B × B) : ℂ := Φ p.1 * pairingCharacter ψ β p.2 p.1 * Ψ p.2
  have hF : Continuous F₀ :=
    ((Φ.continuous.comp continuous_fst).mul (he.continuous.comp continuous_swap)).mul
      (Ψ.continuous.comp continuous_snd)
  have hFc : HasCompactSupport F₀ := by
    apply HasCompactSupport.intro (Φ.hasCompactSupport.prod Ψ.hasCompactSupport)
    rintro ⟨x, y⟩ hxy
    by_contra h
    exact hxy ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
      subset_tsupport _ (right_ne_zero_of_mul h)⟩
  have hI : Integrable F₀ (ν.measure.prod ν.measure) := hF.integrable_of_hasCompactSupport hFc
  calc
    _ = ∫ y, ∫ x, F₀ (x, y) ∂ν.measure ∂ν.measure := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [simpleFourier, ← integral_mul_const]
      rfl
    _ = ∫ x, ∫ y, F₀ (x, y) ∂ν.measure ∂ν.measure := (integral_integral_swap hI).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [simpleFourier, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      dsimp only [F₀, pairingCharacter]
      rw [hβ.isSymm.eq y x]
      simp only [β, reducedTracePairing_apply]
      ring

end Trace

section Translations

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
  {B : Type u} [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B]
  [IsSimpleRing B] [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] {n : ℕ}

/-- Right multiplication by a unit is a homeomorphism of the underlying algebra. -/
def unitRightHomeomorph [IsTopologicalRing B] (g : Bˣ) : B ≃ₜ B where
  toEquiv := g.mulRight
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.mul continuous_const

/-- Right multiplication has the same additive measure scaling as left multiplication. -/
theorem map_mul_right_addHaar_eq_simpleHaarDensity (ν : AdditiveHaarMeasure B) (g : Bˣ) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B],
      ν.measure.map (fun x => x * (g : B)) = simpleHaarDensity T g • ν.measure := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  have : IsArtinianRing B := IsArtinianRing.of_finite F.Carrier B
  have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  have h := pairingHaarPreservation (traceFormPairing F.Carrier B) ν.measure
    isInvariantPairing_traceFormPairing g⁻¹
  have e : (fun x : B => x * (g : B)) =
      (conjugationHomeomorph g⁻¹ : B → B) ∘ (fun x : B => (g : B) * x) := by
    funext x
    change x * (g : B) = (g⁻¹ : Bˣ).val * ((g : B) * x) * ((g⁻¹)⁻¹ : Bˣ).val
    simp
  rw [e, ← Measure.map_map (conjugationHomeomorph g⁻¹).continuous.measurable
    (measurable_const_mul _), map_mul_left_addHaar_eq_simpleHaarDensity T,
    Measure.map_smul _ (conjugationHomeomorph g⁻¹).continuous.measurable.aemeasurable, h.map_eq]

omit [IsSimpleRing B] in
/-- Left pullback of a test becomes right inverse pullback after Fourier transform. -/
theorem simpleFourier_leftTranslate (ν : AdditiveHaarMeasure B) (g : Bˣ)
    (Φ : B → ℂ) (x : B) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B] (ψ : UnitaryAdditiveCharacter F.Carrier),
      simpleFourier ψ n ν.measure (fun y => Φ ((g : B) * y)) x =
        (simpleHaarDensity T g : ℂ) * simpleFourier ψ n ν.measure Φ (x * (g⁻¹ : Bˣ).val) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ ψ
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  let L := (unitLeftHomeomorph g).toMeasurableEquiv
  let f (y : B) := Φ y * ψ.complex (reducedTraceOf n ((x * (g⁻¹ : Bˣ).val) * y))
  have he : (fun y => Φ ((g : B) * y) * ψ.complex (reducedTraceOf n (x * y))) = f ∘ L := by
    funext y
    change _ = Φ ((g : B) * y) *
      ψ.complex (reducedTraceOf n ((x * (g⁻¹ : Bˣ).val) * ((g : B) * y)))
    rw [← mul_assoc (x * (g⁻¹ : Bˣ).val), mul_assoc x, Units.inv_mul, mul_one]
  rw [simpleFourier, he]
  change (∫ y, f (L y) ∂ν.measure) = _
  rw [← L.measurableEmbedding.integral_map f]
  change (∫ y, f y ∂ν.measure.map (fun y : B => (g : B) * y)) = _
  rw [map_mul_left_addHaar_eq_simpleHaarDensity T, integral_smul_nnreal_measure]
  rfl

/-- Right pullback of a test becomes left inverse pullback after Fourier transform. -/
theorem simpleFourier_rightTranslate (ν : AdditiveHaarMeasure B) (g : Bˣ)
    (Φ : B → ℂ) (x : B) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B] (ψ : UnitaryAdditiveCharacter F.Carrier),
      simpleFourier ψ n ν.measure (fun y => Φ (y * (g : B))) x =
        (simpleHaarDensity T g : ℂ) * simpleFourier ψ n ν.measure Φ ((g⁻¹ : Bˣ).val * x) := by
  let := T.topology
  intro _ ψ
  let := T.valuativeRel
  let := T.localField
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  let L := (unitRightHomeomorph g).toMeasurableEquiv
  let f (y : B) := Φ y * ψ.complex (reducedTraceOf n (((g⁻¹ : Bˣ).val * x) * y))
  have he : (fun y => Φ (y * (g : B)) * ψ.complex (reducedTraceOf n (x * y))) = f ∘ L := by
    funext y
    change _ = Φ (y * (g : B)) * ψ.complex
      (reducedTraceOf n (((g⁻¹ : Bˣ).val * x) * (y * (g : B))))
    rw [mul_assoc ((g⁻¹ : Bˣ).val), reducedTraceOf_mul_comm (K := F.Carrier) (g⁻¹ : Bˣ).val,
      mul_assoc x, mul_assoc y, Units.mul_inv, mul_one]
  rw [simpleFourier, he]
  change (∫ y, f (L y) ∂ν.measure) = _
  rw [← L.measurableEmbedding.integral_map f]
  change (∫ y, f y ∂ν.measure.map (fun y : B => y * (g : B))) = _
  rw [map_mul_right_addHaar_eq_simpleHaarDensity T, integral_smul_nnreal_measure]
  rfl

/-- The Fourier exchange with a unit argument includes precisely the additive Jacobian. -/
theorem integral_simpleFourier_cross (ν : AdditiveHaarMeasure B) (hn : 0 < n)
    (g : Bˣ) (Φ Ψ : SchwartzBruhat B) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B] (ψ : UnitaryAdditiveCharacter F.Carrier),
      (simpleHaarDensity T g : ℂ) *
        (∫ x, simpleFourier ψ n ν.measure Φ (x * (g⁻¹ : Bˣ).val) * Ψ x ∂ν.measure) =
      ∫ y, Φ ((g : B) * y) * simpleFourier ψ n ν.measure Ψ y ∂ν.measure := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ ψ
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  have : IsArtinianRing B := IsArtinianRing.of_finite F.Carrier B
  have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let Φ' := Hecke.TestFunction.pullback (unitLeftHomeomorph g) Φ
  have he := integral_simpleFourier_mul_exchange ψ hn ν Φ' Ψ
  change (∫ x, simpleFourier ψ n ν.measure (fun y => Φ ((g : B) * y)) x * Ψ x ∂ν.measure) = _ at he
  simp_rw [simpleFourier_leftTranslate T ν, mul_assoc, integral_const_mul] at he
  exact he

end Translations

end Langlands.GodementJacquet.SimpleAlgebra
