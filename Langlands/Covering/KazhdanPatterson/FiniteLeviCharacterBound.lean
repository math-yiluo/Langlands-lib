import Langlands.Covering.KazhdanPatterson.CommonJacquetTest
import Langlands.Covering.KazhdanPatterson.FiniteCentralTraceBound
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Representation.Exponents.NormalizedIwahoriEigenCoefficient
import Langlands.Representation.Twist.AdmissibilityProof

/-! # Finite control of character values through the normalized Jacquet module -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis JacquetLanglands

variable {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  (T : ClosedSemidirect.Triple G) (O : Subgroup G) {ι : Type*}
  (π : SmoothRep.{0, 0, 0} ℂ G) (hπ : π.IsAdmissible) (z : ι → Subgroup.center T.M)

/-- A fixed finite subfamily controls the normalized ambient character on all
translates admitting simultaneous contractions on finite subsets. -/
def HasFiniteLeviCharacterBound : Prop :=
  ∃ (s : Set ι) (C : ℝ), s.Finite ∧ 0 ≤ C ∧
    ∀ (m : T.M) (c : ι → ℂ),
      (∀ t : Set ι, t.Finite → Jacquet.HasSimultaneousIwahoriBasis T.U T.M O
        (fun i : t => ((z i.val).val * m).val)) →
      (∀ i, HasCharacterValue π.representation hπ ((z i).val * m).val (c i)) →
      ∀ (b : ℂ) (A : ℝ), 0 ≤ A →
        (∀ i ∈ s, ‖b * ((T.inverseHalfModulus ((z i).val * m) : ℂ) * c i)‖ ≤ A) →
        ∀ i, ‖b * ((T.inverseHalfModulus ((z i).val * m) : ℂ) * c i)‖ ≤ C * A

variable [LocallyCompactSpace T.M] [MeasurableSpace T.M] [BorelSpace T.M]


set_option maxHeartbeats 800000 in
/-- Transfer a trace bound on the normalized Jacquet module to ambient character values. -/
theorem hasFiniteLeviCharacterBound_of_trace :
    let J := (ClosedSemidirect.trivialRadicalCharacter T).normalizedLocalizationFunctor.obj π
    ∀ hJ : J.IsAdmissible, HasFiniteCentralTraceBound J hJ z →
      HasFiniteLeviCharacterBound T O π hπ z := by
  intro J hJ hb
  obtain ⟨s, C, hs, hC, hbound⟩ := hb
  refine ⟨s, C, hs, hC, ?_⟩
  intro m c hbasis hc b A hA hsmall i
  let t := insert i s
  have ht : t.Finite := hs.insert i
  have : Finite t := ht
  let ν : Measure T.M := Measure.haar
  let e := Aubert.General.normalizedJacquetOrdinaryEquiv T.U T.M T.closed_U T.normalizes π
  have htw : IsAdmissible (twist T.inverseHalfModulus
      (Jacquet.action π.representation T.U T.M T.normalizes)) :=
    (isAdmissible_iff_of_equiv e).mp hJ
  have hJac := (isAdmissible_twist_iff T.inverseHalfModulus _ T.isOpen_ker_inverseHalfModulus).mp htw
  obtain ⟨f, hf⟩ := Jacquet.hasCommonTranslatedTest_of_iwahori hπ T.closed_M T.normalizes
    hJac ν T.inverseHalfModulus T.isOpen_ker_inverseHalfModulus htw
    (fun j : t => (z j.val).val * m) (hbasis t ht) (fun j => c j.val) (fun j => hc j.val)
  have he (j : ι) (hj : j ∈ t) : Character.distribution ν (J).representation hJ
      (Hecke.TestFunction.leftTranslate (z j).val (Hecke.TestFunction.leftTranslate m f)) =
      (T.inverseHalfModulus ((z j).val * m) : ℂ) * c j := by
    rw [← Hecke.TestFunction.leftTranslate_mul, Character.distribution_eq_of_equiv ν hJ htw e]
    exact hf ⟨j, hj⟩
  rw [← he i (Set.mem_insert i s)]
  apply hbound ν _ b A hA _ i
  intro j hj
  rw [he j (Set.mem_insert_of_mem _ hj)]
  exact hsmall j hj

end Langlands.KazhdanPatterson
