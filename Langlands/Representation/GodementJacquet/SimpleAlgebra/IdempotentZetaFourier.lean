import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentZetaInvariants
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicFourier
import Langlands.HarmonicAnalysis.UnitConjugation.TraceFormPairing
import Langlands.HarmonicAnalysis.Bicharacter.SelfDualMeasure

/-! # Reduced-trace Fourier transformation and the parabolic marginal -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure
open Langlands.Automorphic.DivisionHeckeClass Langlands.CentralSimple
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation
open IdempotentCentralizer
open scoped NNReal

universe u

section TraceForm

variable (F : Type u) [Field F] (B : Type u) [Ring B] [Algebra F B]

/-- The trace pairing with the regular trace divided by the reduced degree. -/
def simpleTraceForm : LinearMap.BilinForm F B :=
  (reducedDegree F B : F)⁻¹ • traceFormPairing F B

@[simp] theorem simpleTraceForm_apply (y x : B) :
    simpleTraceForm F B y x = reducedTraceOf (F := F) (reducedDegree F B) (y * x) := rfl

variable [CharZero F] [FiniteDimensional F B] [IsSimpleRing B]

/-- The normalized trace form is an invariant pairing in characteristic zero. -/
theorem isInvariantPairing_simpleTraceForm : IsInvariantPairing (simpleTraceForm F B) := by
  have : IsSemisimpleRing B := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr
    (IsArtinianRing.of_finite F B)
  have h := isInvariantPairing_traceFormPairing (F := F) (A := B)
  have hn : (reducedDegree F B : F) ≠ 0 := by exact_mod_cast (reducedDegree_pos F B).ne'
  have happ (x y : B) : simpleTraceForm F B x y =
      (reducedDegree F B : F)⁻¹ * traceFormPairing F B x y := rfl
  refine ⟨⟨fun x y => ?_⟩, ⟨fun x hx => ?_, fun y hy => ?_⟩, fun g x y => ?_⟩
  · simp only [happ, h.isSymm.eq x y]
  · apply h.nondegenerate.1 x
    intro y
    exact (mul_eq_zero.mp ((happ x y).symm.trans (hx y))).resolve_left (inv_ne_zero hn)
  · apply h.nondegenerate.2 y
    intro x
    exact (mul_eq_zero.mp ((happ x y).symm.trans (hy x))).resolve_left (inv_ne_zero hn)
  · simp only [happ, h.conj_invariant g x y]

end TraceForm

section SimpleFourier

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
variable {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSimpleRing B]
  [TopologicalSpace B] [IsModuleTopology F B] [MeasurableSpace B] [BorelSpace B]

/-- The simple-algebra Fourier transform on Schwartz–Bruhat functions. -/
def simpleFourierSB (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure B) :
    SchwartzBruhat B →ₗ[ℂ] SchwartzBruhat B :=
  let h := isInvariantPairing_simpleTraceForm F B
  pairingFourierSB ψ h.isSymm h.nondegenerate μ

@[simp] theorem simpleFourierSB_apply (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure B)
    (Φ : SchwartzBruhat B) (y : B) :
    simpleFourierSB ψ μ Φ y = simpleFourier ψ (reducedDegree F B) μ.measure Φ y := by
  simp only [simpleFourierSB, pairingFourierSB_apply, simpleFourier, simpleTraceForm_apply, UnitaryAdditiveCharacter.complex_apply, mul_comm]

/-- Every Schwartz–Bruhat function is the reduced-trace Fourier transform of a
Schwartz–Bruhat function for the supplied Haar measure. -/
theorem simpleFourierSB_surjective (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure B) :
    Function.Surjective (simpleFourierSB ψ μ) := by
  let : T2Space B := t2Space_of_finiteDimensional F B
  let : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F B
  let : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F B
  let : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup F B
  let : CompactOpenExhaustion B := compactOpenExhaustion_of_finiteDimensional F B
  let h := isInvariantPairing_simpleTraceForm F B
  let χ := pairingCharacter ψ (simpleTraceForm F B)
  have hχ : IsSelfDualBicharacter χ := isSelfDualBicharacter_pairingCharacter ψ h.isSymm h.nondegenerate
  let C : ℂ := (bicharacterFourierConstant μ.measure χ : ℝ)
  have hC : C ≠ 0 := Complex.ofReal_ne_zero.mpr (bicharacterFourierConstant_pos _ _).ne'
  intro Φ
  let Φ₀ := Φ.compLeftInverse (fun x => -x) (fun x => -x) continuous_neg continuous_neg neg_neg
  refine ⟨C⁻¹ • simpleFourierSB ψ μ Φ₀, ?_⟩
  ext x
  rw [map_smul]
  change C⁻¹ * bicharacterFourier μ.measure χ
      (bicharacterFourier μ.measure χ (Φ₀ : B → ℂ)) x = Φ x
  rw [bicharacterFourier_bicharacterFourier_eq hχ μ.measure Φ₀.property, ← mul_assoc]
  change C⁻¹ * C * Φ (- -x) = Φ x
  rw [inv_mul_cancel₀ hC, one_mul, neg_neg]

end SimpleFourier

section Marginal

variable (F : Type u) [Field F] [CharZero F]
variable {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B]
  [Algebra.IsCentral F B] [IsSimpleRing B]
variable {e : B} (he : IsIdempotentElem e)

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e

variable [IsSimpleRing he.Corner] [IsSimpleRing he.one_sub.Corner]

private theorem simpleTraceForm_diagonal (a a' : he.Corner) (d d' : he.one_sub.Corner) :
    simpleTraceForm F B (diagonalCornerEquiv F he (a, d)).val
        (diagonalCornerEquiv F he (a', d')).val =
      simpleTraceForm F he.Corner a a' + simpleTraceForm F he.one_sub.Corner d d' := by
  rw [simpleTraceForm_apply, ← Subalgebra.coe_mul, ← map_mul]
  change reducedTraceOf (F := F) (reducedDegree F B) ((a * a').val + (d * d').val) = _
  simpa only [simpleTraceForm_apply, Submodule.coe_zero, add_zero] using
    reducedTraceOf_block_sum F he (a * a') (d * d') (0 : Upper)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [TopologicalSpace B] [IsModuleTopology F B] [MeasurableSpace B] [BorelSpace B]
variable [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner]
  [MeasurableSpace he.Corner] [BorelSpace he.Corner]
variable [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner]
  [MeasurableSpace he.one_sub.Corner] [BorelSpace he.one_sub.Corner]

/-- The forward upper-corner marginal and the marginal of its ambient Fourier transform have
matched tensor expansions. The dual expansion has a single positive scalar, independent of
the test, from the choice of additive Haar measures. -/
theorem exists_matchedParabolicMarginals (ψ : UnitaryAdditiveCharacter F)
    (μ : AdditiveHaarMeasure B) (μ₁ : AdditiveHaarMeasure he.Corner) (μ₂ : AdditiveHaarMeasure he.one_sub.Corner)
    (ν : Measure Upper) [ν.IsAddHaarMeasure] :
    letI : T2Space B := t2Space_of_finiteDimensional F B
    ∃ c : ℝ≥0, 0 < c ∧ ∀ Φ : SchwartzBruhat B,
      ∃ (N : ℕ) (α : Fin N → SchwartzBruhat he.Corner) (β : Fin N → SchwartzBruhat he.one_sub.Corner),
        (∀ a d, parabolicConstantTerm F he ν Φ (diagonalCornerEquiv F he (a, d)) =
          ∑ i, α i a * β i d) ∧
        (∀ a d, parabolicConstantTerm F he ν (simpleFourierSB ψ μ Φ)
            (diagonalCornerEquiv F he (a, d)) =
          (c : ℂ) * ∑ i, simpleFourierSB ψ μ₁ (α i) a * simpleFourierSB ψ μ₂ (β i) d) := by
  classical
  let : T2Space B := t2Space_of_finiteDimensional F B
  let : T2Space he.Corner := t2Space_of_finiteDimensional F he.Corner
  let : T2Space he.one_sub.Corner := t2Space_of_finiteDimensional F he.one_sub.Corner
  let : IsModuleTopology F Levi := isModuleTopology_submodule (Levi).toSubmodule
  let : LocallyCompactSpace Levi := locallyCompactSpace_of_finiteDimensional F Levi
  let : SecondCountableTopology Levi := secondCountableTopology_of_finiteDimensional F Levi
  let : IsTopologicalAddGroup Levi := IsModuleTopology.isTopologicalAddGroup F Levi
  let : IsTopologicalAddGroup he.Corner := IsModuleTopology.isTopologicalAddGroup F he.Corner
  let : IsTopologicalAddGroup he.one_sub.Corner := IsModuleTopology.isTopologicalAddGroup F he.one_sub.Corner
  let : SecondCountableTopology he.Corner := secondCountableTopology_of_finiteDimensional F he.Corner
  let : SecondCountableTopology he.one_sub.Corner := secondCountableTopology_of_finiteDimensional F he.one_sub.Corner
  let : LocallyCompactSpace he.Corner := locallyCompactSpace_of_finiteDimensional F he.Corner
  let : LocallyCompactSpace he.one_sub.Corner := locallyCompactSpace_of_finiteDimensional F he.one_sub.Corner
  let : SigmaFinite μ₁.measure := inferInstance
  let : SigmaFinite μ₂.measure := inferInstance
  let h := isInvariantPairing_simpleTraceForm F B
  obtain ⟨μM, hM⟩ := idempotentParabolicFourier F e he ψ (simpleTraceForm F B) h μ ν
  let E := diagonalCornerHomeomorph F he
  let productMeasure : Measure (he.Corner × he.one_sub.Corner) := μ₁.measure.prod μ₂.measure
  let μProduct := productMeasure.map E
  let : μProduct.IsAddHaarMeasure := E.isAddHaarMeasure_map productMeasure
  let c := addHaarScalarFactor μM.measure μProduct
  have hc : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hμM : μM.measure = c • μProduct := isAddLeftInvariant_eq_smul _ _
  refine ⟨c, hc, fun Φ => ?_⟩
  let T := parabolicConstantTerm F he ν Φ
  let T' := T.compLeftInverse E E.symm E.continuous E.symm.continuous E.symm_apply_apply
  obtain ⟨N, α, β, hαβ⟩ := T'.exists_tensor_expansion
  refine ⟨N, α, β, hαβ, fun a d => ?_⟩
  let y := diagonalCornerEquiv F he (a, d)
  have hform (x : he.Corner × he.one_sub.Corner) :
      (simpleTraceForm F B).restrict (Levi).toSubmodule y (E x) =
        simpleTraceForm F he.Corner a x.1 + simpleTraceForm F he.one_sub.Corner d x.2 :=
    simpleTraceForm_diagonal F he a x.1 d x.2
  change parabolicConstantTerm F he ν (pairingFourierSB ψ h.isSymm h.nondegenerate μ Φ) y = _
  rw [hM Φ, pairingFourierSB_apply, hμM, integral_smul_nnreal_measure]
  change (c : ℂ) * (∫ x : Levi, ψ.complex
      ((simpleTraceForm F B).restrict (Levi).toSubmodule y x) * T x ∂μProduct) = _
  congr 1
  change (∫ x : Levi, ψ.complex
      ((simpleTraceForm F B).restrict (Levi).toSubmodule y x) * T x
      ∂productMeasure.map E.toHomeomorph.toMeasurableEquiv) = _
  rw [integral_map_equiv]
  have hsum : (fun x : he.Corner × he.one_sub.Corner => ψ.complex
      ((simpleTraceForm F B).restrict (Levi).toSubmodule y (E x)) * T (E x)) =
        fun x => ∑ i, (ψ.complex (simpleTraceForm F he.Corner a x.1) * α i x.1) *
          (ψ.complex (simpleTraceForm F he.one_sub.Corner d x.2) * β i x.2) := by
    funext x
    rw [hform, AddChar.map_add_eq_mul, show T (E x) = T' x from rfl, hαβ x.1 x.2,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change (∫ x : he.Corner × he.one_sub.Corner, ψ.complex
      ((simpleTraceForm F B).restrict (Levi).toSubmodule y (E x)) * T (E x) ∂productMeasure) = _
  rw [hsum, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    change (∫ x : he.Corner × he.one_sub.Corner, (ψ.complex (simpleTraceForm F he.Corner a x.1) * α i x.1) *
      (ψ.complex (simpleTraceForm F he.one_sub.Corner d x.2) * β i x.2) ∂μ₁.measure.prod μ₂.measure) = _
    exact integral_prod_mul (μ := μ₁.measure) (ν := μ₂.measure)
      (fun x : he.Corner => ψ.complex (simpleTraceForm F he.Corner a x) * α i x)
      (fun x : he.one_sub.Corner => ψ.complex (simpleTraceForm F he.one_sub.Corner d x) * β i x)
  · intro i _
    have h₁ : Integrable (fun x : he.Corner => ψ.complex (simpleTraceForm F he.Corner a x) * α i x)
        μ₁.measure :=
      (ψ.continuous_complex.comp (continuous_of_linearMap' (simpleTraceForm F he.Corner a))).mul
        (α i).continuous |>.integrable_of_hasCompactSupport (α i).hasCompactSupport.mul_left
    have h₂ : Integrable (fun x : he.one_sub.Corner => ψ.complex (simpleTraceForm F he.one_sub.Corner d x) * β i x)
        μ₂.measure :=
      (ψ.continuous_complex.comp (continuous_of_linearMap' (simpleTraceForm F he.one_sub.Corner d))).mul
        (β i).continuous |>.integrable_of_hasCompactSupport (β i).hasCompactSupport.mul_left
    exact h₁.smul_prod h₂

end Marginal

end Langlands.GodementJacquet.SimpleAlgebra
