import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInductionZetaDataStatement
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentMatchedZetaExpansion
import Langlands.LocalField.PadicResidueNormalization
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Zeta data for representations induced from idempotent parabolics -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.LocalField Langlands.CentralSimple
open Langlands.Automorphic.DivisionHeckeClass Langlands.RankinSelberg

universe u uV

section UnitData

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B]
  [Algebra.IsCentral F B] [IsSimpleRing B] [TopologicalSpace B] [IsModuleTopology F B]
  [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ Bˣ V)

private theorem unitCoefficients_of_simpleZetaData (q : ℕ) (ψ : UnitaryAdditiveCharacter F)
    (hσ : IsSmooth σ)
    (h : HasSimpleZetaData q (residueNormalizedAbsoluteValue F) (reducedDegree F B) ψ σ) :
    ∃ G : RatFunc ℂ, G ≠ 0 ∧ ∃ (μ : AdditiveHaarMeasure B) (ν : Measure Bˣ), ν.IsHaarMeasure ∧
      ∀ (T : SchwartzBruhat B) (ℓ : SmoothDual σ) (v : V),
        HasUnitZetaPair F q ψ μ ν G T (fun g => smoothDualPairing σ ℓ (σ g v)) := by
  obtain ⟨G, hG, m, hm, h⟩ := h
  let : m.IsAddHaarMeasure := hm
  let : T2Space B := t2Space_of_finiteDimensional F B
  let : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F B
  let : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F B
  let μ : AdditiveHaarMeasure B := ⟨m, hm, inferInstance⟩
  obtain ⟨ν, hν, hCompare⟩ := exists_simpleZetaUnitHaar (F := F) m
  refine ⟨G, hG, μ, ν, hν, ?_⟩
  intro T ℓ v
  let f (g : Bˣ) := smoothDualPairing σ ℓ (σ g v)
  have hf : extendUnitCoeff f ∈ simpleCoefficients σ := by
    constructor
    · have he : (fun g : Bˣ => extendUnitCoeff f g.val) = f := funext (extendUnitCoeff_coe f)
      rw [he]
      apply Submodule.subset_span
      exact ⟨ℓ, ⟨v, hσ v⟩, rfl⟩
    · exact fun _ hx => extendUnitCoeff_of_not_isUnit _ hx
  obtain ⟨R, D, hR, hD, hEq⟩ := h T (extendUnitCoeff f) hf
  have hFourier : simpleFourier ψ (reducedDegree F B) m (T : B → ℂ) = simpleFourierSB ψ μ T :=
    funext fun y => (simpleFourierSB_apply ψ μ T y).symm
  rw [hFourier, funext (extendUnitCoeff_inverse f)] at hD
  exact ⟨R, D, (hasShiftedUnitZetaValue_iff F q m ν hCompare T f R).mpr hR,
    (hasShiftedUnitZetaValue_iff F q m ν hCompare (simpleFourierSB ψ μ T) (fun g => f g⁻¹) D).mpr hD, hEq⟩

omit [BorelSpace Bˣ] in
private theorem hasUnitZetaPair_of_mem_span {q : ℕ} (hq : 1 < q) (ψ : UnitaryAdditiveCharacter F)
    (μ : AdditiveHaarMeasure B) (ν : Measure Bˣ) (G : RatFunc ℂ) (T : SchwartzBruhat B)
    (h : ∀ (ℓ : SmoothDual σ) (v : V),
      HasUnitZetaPair F q ψ μ ν G T (fun g => smoothDualPairing σ ℓ (σ g v)))
    (f : Bˣ → ℂ) (hf : f ∈ biSmoothMatrixCoefficients σ) : HasUnitZetaPair F q ψ μ ν G T f := by
  classical
  let S : Set (Bˣ → ℂ) := {f | ∃ (ℓ : SmoothDual σ) (v : smoothVectors σ), biSmoothCoefficient σ ℓ v = f}
  obtain ⟨a, ha⟩ := (Finsupp.mem_span_iff_linearCombination ℂ S f).mp hf
  have he : f = fun g => ∑ i : a.support, a i.val * i.val.val g := by
    rw [← ha, Finsupp.linearCombination_apply]
    funext g
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (Finset.sum_attach a.support (fun i : S => a i * i.val g)).symm
  rw [he]
  apply hasUnitZetaPair_sum F hq ψ μ ν G T (fun i : a.support => a i.val) (fun i => i.val.val)
  intro i
  obtain ⟨ℓ, v, hv⟩ := i.val.property
  rw [← hv]
  exact h ℓ v.val

omit [BorelSpace Bˣ] in
private theorem simpleZetaData_of_unitCoefficients {q : ℕ} (hq : 1 < q)
    (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure B) (ν : Measure Bˣ)
    (hν : ∀ Φ f : B → ℂ, (∀ x, ¬ IsUnit x → f x = 0) → ∀ s : ℂ,
      (Integrable (simpleZetaIntegrand (residueNormalizedAbsoluteValue F) (reducedDegree F B) Φ f s) μ.measure ↔
        Integrable (unitZetaIntegrand (F := F) Φ f s) ν) ∧
        simpleZetaIntegral (residueNormalizedAbsoluteValue F) (reducedDegree F B) μ.measure Φ f s =
          ∫ g, unitZetaIntegrand (F := F) Φ f s g ∂ν)
    (G : RatFunc ℂ) (hG : G ≠ 0)
    (h : ∀ (T : SchwartzBruhat B) (ℓ : SmoothDual σ) (v : V),
      HasUnitZetaPair F q ψ μ ν G T (fun g => smoothDualPairing σ ℓ (σ g v))) :
    HasSimpleZetaData q (residueNormalizedAbsoluteValue F) (reducedDegree F B) ψ σ := by
  refine ⟨G, hG, μ.measure, μ.isAddHaar, ?_⟩
  intro Φ f hf
  let g (u : Bˣ) := f u.val
  have he : extendUnitCoeff g = f := extendUnitCoeff_restrict f hf.2
  obtain ⟨R, D, hR, hD, hEq⟩ := hasUnitZetaPair_of_mem_span F σ hq ψ μ ν G Φ (h Φ) g hf.1
  have hF : simpleFourier ψ (reducedDegree F B) μ.measure (Φ : B → ℂ) = simpleFourierSB ψ μ Φ :=
    funext fun y => (simpleFourierSB_apply ψ μ Φ y).symm
  rw [← he, hF, funext (extendUnitCoeff_inverse g)]
  exact ⟨R, D, (hasShiftedUnitZetaValue_iff F q μ.measure ν hν Φ g R).mp hR,
    (hasShiftedUnitZetaValue_iff F q μ.measure ν hν (simpleFourierSB ψ μ Φ) (fun u => g u⁻¹) D).mp hD, hEq⟩

end UnitData

set_option maxHeartbeats 800000 in
/-- Zeta data pass from the two corners to normalized induction from the idempotent parabolic. -/
theorem idempotentInductionZetaData : IdempotentInductionZetaDataStatement := by
  intro p hp F TF
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : TopologicalSpace F.Carrier := TF.topology
  let : ValuativeRel F.Carrier := TF.valuativeRel
  let : IsNonarchimedeanLocalField F.Carrier := TF.localField
  intro n B hRing hAlg hFinite hCentral hSimple hDim e he he₀ he₁ n₁ n₂ hDim₁ hDim₂
  let : IsSimpleRing B := hSimple
  let : Algebra.IsCentral F.Carrier B := hCentral
  let : TopologicalSpace B := moduleTopology F.Carrier B
  let : IsModuleTopology F.Carrier B := ⟨rfl⟩
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  let : TopologicalSpace he.Corner := moduleTopology F.Carrier he.Corner
  let : IsModuleTopology F.Carrier he.Corner := ⟨rfl⟩
  let : MeasurableSpace he.Corner := borel he.Corner
  let : BorelSpace he.Corner := ⟨rfl⟩
  let : TopologicalSpace he.one_sub.Corner := moduleTopology F.Carrier he.one_sub.Corner
  let : IsModuleTopology F.Carrier he.one_sub.Corner := ⟨rfl⟩
  let : MeasurableSpace he.one_sub.Corner := borel he.one_sub.Corner
  let : BorelSpace he.one_sub.Corner := ⟨rfl⟩
  intro ψ V₁ hV₁ hM₁ σ₁ V₂ hV₂ hM₂ σ₂ hσ₁ hσ₂ _ _ hZ₁ hZ₂
  let : MeasurableSpace Bˣ := borel Bˣ
  let : BorelSpace Bˣ := ⟨rfl⟩
  let : MeasurableSpace (he.Corner)ˣ := borel (he.Corner)ˣ
  let : BorelSpace (he.Corner)ˣ := ⟨rfl⟩
  let : MeasurableSpace (he.one_sub.Corner)ˣ := borel (he.one_sub.Corner)ˣ
  let : BorelSpace (he.one_sub.Corner)ˣ := ⟨rfl⟩
  have hc : 1 - e ≠ 0 := sub_ne_zero.mpr he₁.symm
  let : IsSimpleRing he.Corner := Brauer.isSimpleRing_corner F.Carrier he he₀
  let : Algebra.IsCentral F.Carrier he.Corner := Brauer.isCentral_corner (K := F.Carrier) he he₀
  let : IsSimpleRing he.one_sub.Corner := Brauer.isSimpleRing_corner F.Carrier he.one_sub hc
  let : Algebra.IsCentral F.Carrier he.one_sub.Corner := Brauer.isCentral_corner (K := F.Carrier) he.one_sub hc
  have hn : reducedDegree F.Carrier B = n := by rw [reducedDegree, hDim, pow_two, Nat.sqrt_eq]
  have hn₁ : reducedDegree F.Carrier he.Corner = n₁ := by rw [reducedDegree, hDim₁, pow_two, Nat.sqrt_eq]
  have hn₂ : reducedDegree F.Carrier he.one_sub.Corner = n₂ := by rw [reducedDegree, hDim₂, pow_two, Nat.sqrt_eq]
  have hnSum := (idempotentSplitChart F.Carrier (AlgebraicClosure F.Carrier) he).reducedDegree_eq
  have hAbs : (residueNormalizedAbsoluteValue F.Carrier : F.Carrier → ℝ) = TF.normalizedAbs :=
    funext TF.residueNormalizedAbsoluteValue_eq_normalizedAbs
  have hq : 1 < TF.residueCardinality := by
    rw [← TF.general_residueCardinality_eq]
    exact residueCardinality_gt_one F.Carrier
  rw [← hAbs, ← hn₁] at hZ₁
  rw [← hAbs, ← hn₂] at hZ₂
  change HasSimpleZetaData TF.residueCardinality TF.normalizedAbs n ψ (idempotentInduced F.Carrier he σ₁ σ₂)
  rw [← hAbs, ← hn]
  obtain ⟨G₁, hG₁, μ₁, ν₁, hν₁, h₁⟩ := unitCoefficients_of_simpleZetaData F.Carrier σ₁ _ ψ hσ₁.1 hZ₁
  obtain ⟨G₂, hG₂, μ₂, ν₂, hν₂, h₂⟩ := unitCoefficients_of_simpleZetaData F.Carrier σ₂ _ ψ hσ₂.1 hZ₂
  let : ν₁.IsHaarMeasure := hν₁
  let : ν₂.IsHaarMeasure := hν₂
  let : T2Space B := t2Space_of_finiteDimensional F.Carrier B
  let : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F.Carrier B
  let : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F.Carrier B
  let : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup F.Carrier B
  let μ : AdditiveHaarMeasure B := ⟨addHaar, inferInstance, inferInstance⟩
  obtain ⟨νG, hνG, hCompare⟩ := exists_simpleZetaUnitHaar (F := F.Carrier) μ.measure
  let : νG.IsHaarMeasure := hνG
  obtain ⟨G, hG, h⟩ := exists_unitZetaPair_idempotentInduced F.Carrier he σ₁ σ₂ hq ψ
    μ μ₁ μ₂ νG ν₁ ν₂ G₁ G₂ hG₁ hG₂ hσ₁ hσ₂ hnSum h₁ h₂
  exact simpleZetaData_of_unitCoefficients F.Carrier _ hq ψ μ νG hCompare G hG h

end Langlands.GodementJacquet.SimpleAlgebra
