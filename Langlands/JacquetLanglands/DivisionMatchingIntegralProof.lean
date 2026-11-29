import Langlands.JacquetLanglands.DivisionMatchingIntegralStatement
import Langlands.JacquetLanglands.DivisionMatchingWeylTerms
import Langlands.JacquetLanglands.CorrespondenceInputs.RegularEllipticCorrespondenceProof

/-! # Haar integration of matching functions on the two regular supports -/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory Set BaseChange QuotientIntegration CentralSimple

universe u

private theorem integral_eq_tsum_of_support
    {X I : Type u} [MeasurableSpace X] [Countable I] {μ : Measure X} {f : X → ℂ}
    (hf : Integrable f μ) (R : I → Set X) (hm : ∀ i, MeasurableSet (R i))
    (hd : Pairwise (fun i j => Disjoint (R i) (R j)))
    (h : Function.support f ⊆ ⋃ i, R i) :
    (∫ x, f x ∂μ) = ∑' i, ∫ x in R i, f x ∂μ := by
  have hi : (⋃ i, R i).indicator f = f := by
    funext x
    by_cases hx : x ∈ ⋃ i, R i
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      by_contra! hz
      exact hx (h (Function.mem_support.mpr hz.symm))
  calc
    _ = ∫ x in ⋃ i, R i, f x ∂μ := by rw [← integral_indicator (MeasurableSet.iUnion hm), hi]
    _ = _ := integral_iUnion hm hd hf.integrableOn

/-- The two regular-support integrals are sums of the same comparison over
elliptic torus images. -/
theorem divisionMatchingIntegral : DivisionMatchingIntegralStatement.{u} := by
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hdim
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let _ : MeasurableSpace Dˣ := borel _
  have _ : BorelSpace Dˣ := ⟨rfl⟩
  have := Langlands.JacquetLanglands.isTopologicalRing F D
  intro μ _ μ' _ f f' hf hf' hfi hfi' hm
  classical
  obtain ⟨S, hS⟩ := WeylTorus.exists_isRepresentativeSet F n
  let I := {T : S // ∃ g : GeneralLinear n F, IsRegularElliptic g ∧ glCentralizer g = T.val.val}
  let T (i : I) : WeylTorus F n := i.val.val
  have hM (i : I) : Nonempty (DivisionWeylTorusMatch (D := D) (T i)) := by
    obtain ⟨g, hg, hT⟩ := i.property
    obtain ⟨z, hz⟩ := regularEllipticCorrespondence F D n hdim g hg
    exact nonempty_divisionWeylTorusMatch (T i) hT hz
  let M (i : I) := (hM i).some
  let R (i : I) := range (T i).ordinaryOrbitMap
  let R' (i : I) := range (M i).orbit
  have hterms (i : I) :
      IsOpen (R i) ∧ IsOpen (R' i) ∧
        (∫ g in R i, f g ∂μ) = ∫ z in R' i, f' z ∂μ' :=
    (M i).integral_eq_on_orbitImages μ μ' hfi hfi' hm
  have hpart := (ordinaryWeylOrbitDecomposition F n S hS).1
  have hcover : (⋃ i, R i) = {g | IsRegularElliptic g} := by
    ext g
    constructor
    · intro hg
      obtain ⟨i, hi⟩ := mem_iUnion.mp hg
      exact (M i).isRegularElliptic_of_mem_range hi
    · intro hg
      obtain ⟨U, ⟨hU, hmem⟩, _⟩ := (hpart g).mp hg.1
      obtain ⟨⟨q, t⟩, heq⟩ := hmem
      obtain ⟨x, rfl⟩ : ∃ x, leftQuotientMap U.val x = q := Quotient.exists_rep _
      have ht : IsRegularElliptic t.val.val := by
        rw [U.ordinaryOrbitMap_mk] at heq
        apply (isRegularElliptic_conj_iff x t.val.val).mp
        exact heq.symm ▸ hg
      let i : I := ⟨⟨U, hU⟩, t.val.val, ht, U.glCentralizer_eq_of_regularPoint t⟩
      exact mem_iUnion.mpr ⟨i, ⟨_, heq⟩⟩
  have hdisj : Pairwise (fun i j : I => Disjoint (R i) (R j)) := by
    intro i j hij
    refine disjoint_left.mpr fun {g} hi hj => hij (Subtype.ext (Subtype.ext ?_))
    have hg : IsRegularSemisimple g := ((M i).isRegularElliptic_of_mem_range hi).1
    obtain ⟨_, _, hu⟩ := (hpart g).mp hg
    exact (hu (T i) ⟨i.val.property, hi⟩).trans (hu (T j) ⟨j.val.property, hj⟩).symm
  have hdeg : reducedDegree F D = n := by
    apply (pow_left_inj₀ (by omega) (by omega) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [pow_two (reducedDegree F D), ← finrank_eq_reducedDegree_mul_self F D, hdim]
  have hcover' : (⋃ i, R' i) = {z | IsRegular F D z} := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      obtain ⟨_, _, hz'⟩ := (M i).exists_corresponds_of_mem_range hi
      exact hz'.2.1
    · intro hz
      have h := exists_corresponds F D z hz
      rw [hdeg] at h
      obtain ⟨g, hg⟩ := h
      have hg' : g ∈ ⋃ i, R i := hcover.symm ▸ hg.1
      obtain ⟨i, hi⟩ := mem_iUnion.mp hg'
      exact mem_iUnion.mpr ⟨i, ((M i).mem_range_iff hg).mp hi⟩
  have hdisj' : Pairwise (fun i j : I => Disjoint (R' i) (R' j)) := by
    intro i j hij
    refine disjoint_left.mpr fun {z} hi hj => ?_
    obtain ⟨g, hg, hc⟩ := (M i).exists_corresponds_of_mem_range hi
    exact disjoint_left.mp (hdisj hij) hg (((M j).mem_range_iff hc).mpr hj)
  have : SecondCountableTopology (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F n
  have : Countable I := hdisj.countable_of_isOpen_disjoint (fun i => (hterms i).1)
    (fun i => (T i).nonempty_range_ordinaryOrbitMap)
  have hleft := integral_eq_tsum_of_support hfi R (fun i => (hterms i).1.measurableSet) hdisj
    (fun g hg => hcover.symm ▸ hf g hg)
  have hright := integral_eq_tsum_of_support hfi' R' (fun i => (hterms i).2.1.measurableSet) hdisj'
    (fun z hz => hcover'.symm ▸ hf' z hz)
  rw [hleft, hright]
  exact tsum_congr fun i => (hterms i).2.2

end Langlands.JacquetLanglands
