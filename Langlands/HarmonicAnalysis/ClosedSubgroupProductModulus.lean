import Langlands.HarmonicAnalysis.ProductDecompositionModulus
import Langlands.Group.HaarModulus
import Langlands.Representation.Aubert.General.Conjugation

/-!
# Haar moduli of closed subgroups along a product decomposition

Let `U` be a closed subgroup of a locally compact group `G` whose inner automorphisms all have
Haar modulus one. Then Haar measure on `U` is right invariant
(`isMulRightInvariant_haar_of_isUnimodularModulus`). If moreover `A` and `V` are closed
subgroups of `U` such that `(a, v) ↦ a v⁻¹` is a homeomorphism `A × V ≃ U`, and `M` normalizes
`U`, `A` and `V`, then for `m ∈ M` the modulus of conjugation by `m` on `U` is the product of
its moduli on `A` and on `V` (`closedRestrictCharacter_eq_mul_of_decomposition`).
-/

noncomputable section

namespace Langlands.HarmonicAnalysis

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G]

/-- A closed subgroup whose inner automorphisms all have Haar modulus one carries a right
invariant Haar measure. -/
theorem isMulRightInvariant_haar_of_isUnimodularModulus {U : Subgroup G}
    (hU : IsClosed (U : Set G)) (h : Aubert.General.IsUnimodularModulus U hU) :
    letI := hU.locallyCompactSpace
    letI : MeasurableSpace U := borel U
    haveI : BorelSpace U := ⟨rfl⟩
    IsMulRightInvariant (haar : Measure U) := by
  have := hU.locallyCompactSpace
  let _ : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  refine ⟨fun g => ?_⟩
  let φ : U ≃ₜ* U :=
    HaarModulus.normalizerConj U ⟨((g⁻¹ : U) : G), Subgroup.le_normalizer (g⁻¹ : U).2⟩
  have hφ : mulEquivHaarChar φ = 1 := by
    have h' := congrArg (fun u : ℝ≥0ˣ => (u : ℝ≥0)) (h g⁻¹)
    exact h'
  have hmap : (haar : Measure U).map φ = haar := by
    have := mulEquivHaarChar_smul_map (haar : Measure U) φ
    rwa [hφ, one_smul] at this
  have hcomp : (fun x : U => x * g) = (fun x => g * x) ∘ φ := by
    funext x
    apply Subtype.ext
    change (x : G) * g = g * ((g : G)⁻¹ * x * ((g : G)⁻¹)⁻¹)
    group
  have hφm : Measurable (fun x : U => φ x) := φ.continuous.measurable
  rw [hcomp, ← Measure.map_map (measurable_const_mul g) hφm]
  change ((haar : Measure U).map φ).map (fun x => g * x) = haar
  rw [hmap, map_mul_left_eq_self]

variable [T2Space G] [SecondCountableTopology G]

/-- **Haar moduli along a product decomposition of a closed subgroup.** If the closed
subgroup `U` is unimodular and `(a, v) ↦ a v⁻¹` is a homeomorphism `A × V ≃ U` for closed
subgroups `A, V ≤ U`, then on a subgroup `M` normalizing all three the modulus of `U` is the
product of the moduli of `A` and `V`. -/
theorem closedRestrictCharacter_eq_mul_of_decomposition {U A V M : Subgroup G}
    (hU : IsClosed (U : Set G)) (hA : IsClosed (A : Set G)) (hV : IsClosed (V : Set G))
    (hAU : A ≤ U) (hVU : V ≤ U)
    (hMU : M ≤ Subgroup.normalizer (U : Set G)) (hMA : M ≤ Subgroup.normalizer (A : Set G))
    (hMV : M ≤ Subgroup.normalizer (V : Set G))
    (hunimod : Aubert.General.IsUnimodularModulus U hU)
    (e : A × V ≃ₜ U) (he : ∀ p, (e p : G) = p.1 * (p.2 : G)⁻¹) (m : M) :
    (HaarModulus.closedRestrictCharacter U hU M hMU m : ℝ≥0) =
      HaarModulus.closedRestrictCharacter A hA M hMA m *
        HaarModulus.closedRestrictCharacter V hV M hMV m := by
  have := hU.locallyCompactSpace
  let : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  have hA' : IsClosed ((A.subgroupOf U : Subgroup U) : Set U) := hA.preimage continuous_subtype_val
  have hV' : IsClosed ((V.subgroupOf U : Subgroup U) : Set U) := hV.preimage continuous_subtype_val
  let : LocallyCompactSpace (A.subgroupOf U) := hA'.locallyCompactSpace
  let : LocallyCompactSpace (V.subgroupOf U) := hV'.locallyCompactSpace
  let : MeasurableSpace (A.subgroupOf U) := borel _
  have : BorelSpace (A.subgroupOf U) := ⟨rfl⟩
  let : MeasurableSpace (V.subgroupOf U) := borel _
  have : BorelSpace (V.subgroupOf U) := ⟨rfl⟩
  let : LocallyCompactSpace A := hA.locallyCompactSpace
  let : LocallyCompactSpace V := hV.locallyCompactSpace
  let : MeasurableSpace A := borel A
  have : BorelSpace A := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let eA := Aubert.General.subgroupOfContinuousEquiv hAU
  let eV := Aubert.General.subgroupOfContinuousEquiv hVU
  let e' : A.subgroupOf U × V.subgroupOf U ≃ₜ U :=
    (eA.toHomeomorph.prodCongr eV.toHomeomorph).trans e
  have he' : ∀ p : A.subgroupOf U × V.subgroupOf U, e' p = (p.1 : U) * (p.2 : U)⁻¹ := by
    intro p
    apply Subtype.ext
    exact he (eA p.1, eV p.2)
  let n : Subgroup.normalizer (U : Set G) := ⟨m, hMU m.2⟩
  let nA : Subgroup.normalizer (A : Set G) := ⟨m, hMA m.2⟩
  let nV : Subgroup.normalizer (V : Set G) := ⟨m, hMV m.2⟩
  let α := HaarModulus.normalizerConj U n
  let αA : A.subgroupOf U ≃ₜ* A.subgroupOf U :=
    (eA.trans (HaarModulus.normalizerConj A nA)).trans eA.symm
  let αV : V.subgroupOf U ≃ₜ* V.subgroupOf U :=
    (eV.trans (HaarModulus.normalizerConj V nV)).trans eV.symm
  have hαA : ∀ a, (αA a : U) = α a := fun a => rfl
  have hαV : ∀ b, (αV b : U) = α b := fun b => rfl
  have hunim : IsMulRightInvariant (haar : Measure U) :=
    isMulRightInvariant_haar_of_isUnimodularModulus hU hunimod
  have : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  have key := mulEquivHaarChar_eq_mul_of_decomposition hunim e' he' α αA αV hαA hαV
  have kA : mulEquivHaarChar αA = mulEquivHaarChar (HaarModulus.normalizerConj A nA) :=
    Aubert.General.mulEquivHaarChar_trans_symm eA _
  have kV : mulEquivHaarChar αV = mulEquivHaarChar (HaarModulus.normalizerConj V nV) :=
    Aubert.General.mulEquivHaarChar_trans_symm eV _
  change mulEquivHaarChar α = mulEquivHaarChar (HaarModulus.normalizerConj A nA) *
    mulEquivHaarChar (HaarModulus.normalizerConj V nV)
  rw [key, kA, kV]

end Langlands.HarmonicAnalysis
