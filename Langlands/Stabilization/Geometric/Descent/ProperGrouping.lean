import Langlands.Stabilization.Geometric.Descent.ProperMatching

/-! # Finite regrouping of the proper contribution by stable classes -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.ProperRow

section Sums

variable {I : Type*} {V : I → Type*} (f : (Σ j, V j) → ℂ)
    (hf : (Function.support f).Finite)

include hf in
private theorem sigma_support : (Function.support fun j => ∑ᶠ u, f ⟨j, u⟩).Finite := by
  apply (hf.image Sigma.fst).subset
  intro j hj
  by_contra hn
  apply hj
  exact finsum_eq_zero_of_forall_eq_zero fun u => by_contra fun hu => hn ⟨⟨j, u⟩, hu, rfl⟩

include hf in
private theorem sigma_finsum : (∑ᶠ z, f z) = ∑ᶠ j, ∑ᶠ u, f ⟨j, u⟩ := by
  have h (j : I) : (Function.support fun u => f ⟨j, u⟩).Finite :=
    hf.preimage sigma_mk_injective.injOn
  have hs : Summable f := summable_of_hasFiniteSupport hf
  rw [← tsum_eq_finsum (L := SummationFilter.unconditional _) hf, hs.tsum_sigma,
    ← tsum_eq_finsum (L := SummationFilter.unconditional _) (sigma_support f hf)]
  exact tsum_congr fun j => tsum_eq_finsum (h j)

end Sums

variable {F : Type} [Field F] [NumberField F] {M : CoefficientSystem.{0,0,0,0} F}
    {W : M.Resolved} {A : CoefficientCase.{0,0,0,0} F} {a : A.D.Γ} {ha : A ∈ W.cases}
    {i : A.G.Index} (b : Choice F (A.G.component i).G)
    {X : ∀ x : ↥(properRows A a), Model ha x} (L : Matches X)

/-- The full stable unipotent sum in each occurring global class. -/
def classSum (X : ∀ x : ↥(properRows A a), Model ha x) : ℂ :=
  ∑ᶠ c : Classes X, ∑ᶠ u : Labels X c, totalTerm b (X := X) ⟨c, u⟩

/-- Contribution of labels outside the images of the global orbits. -/
def unmatched : ℂ :=
  ∑ᶠ z ∈ (Set.univ \ Set.range (regroup L)), totalTerm b z

/-- A sufficient geometric coverage condition, restricted to stable
 elliptic descendant labels with a nonzero transfer factor. -/
def Covers : Prop := ∀ z : Target X,
  z.2.val ∈ ((X (anchor X z.1).1).row (anchor X z.1).2).slice.C.Δell →
    factor (A := A) a (originalPair z) ≠ 0 → z ∈ Set.range (regroup L)

theorem unmatched_zero (h : Covers L) : unmatched b L = 0 := by
  apply finsum_mem_eq_zero_of_forall_eq_zero
  intro z hz
  by_contra hn
  have ht := (X (anchor X z.1).1).support_classTerm (anchor X z.1).2 b z.2 hn
  exact hz.2 (h z ht.1 ht.2)

variable (hf : (Set.range (key X)).Finite)

include hf in
theorem finite_totalTerm : (Function.support (totalTerm b (X := X))).Finite := by
  let : Fintype (Classes X) := hf.fintype
  have h (c : Classes X) : (Function.support fun u => totalTerm b (X := X) ⟨c, u⟩).Finite :=
    (X (anchor X c).1).finite_classTerm (anchor X c).2 b
  apply (Finset.univ.sigma fun c => (h c).toFinset).finite_toSet.subset
  exact fun z hz => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (h z.1).mem_toFinset.mpr hz⟩

include hf in
/-- Finite support on individual orbit entries, prior to cancellation
 within any row or any global class. -/
theorem finite_entries : (Function.support fun z : Entry X => totalTerm b (regroup L z)).Finite :=
  (finite_totalTerm b hf).preimage (regroup_injective L).injOn

include hf in
theorem sum_range : (∑ᶠ z ∈ Set.range (regroup L), totalTerm b z) =
    ∑ᶠ x : ↥(properRows A a), ∑ᶠ d : (X x).Lifts,
      ∑ u : ↥((X x).row d).indices, (X x).summand d b u := by
  let f : Entry X → ℂ := fun z => totalTerm b (regroup L z)
  have h := finite_entries b L hf
  rw [finsum_mem_range (regroup_injective L), sigma_finsum f h,
    sigma_finsum _ (sigma_support f h)]
  apply finsum_congr
  intro x
  apply finsum_congr
  intro d
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun u _ => totalTerm_regroup L b ⟨⟨x, d⟩, u⟩

variable (hs : StableReductionStatement) (ht : InvariantLeviTransportStatement)
    (hdim : DescendantDimensionStatement.{0}) {I : Set (EllipticCase.{0,0,0,0} F)}
    (ih : InductionHypothesis A.G I) (h : ∀ x, (X x).Normalized b) (hr : ∀ x, (X x).Reduction I)

include hs ht hdim ih h hr hf in
/-- Exact comparison, keeping the possible contribution outside the
 image of the global orbit entries separate. -/
theorem regroup_identity : properCoordinate A.C a + unmatched b L = classSum b X := by
  have htgt := finite_totalTerm b hf
  have he := finsum_mem_add_sdiff' (f := totalTerm b (X := X))
    (Set.subset_univ (Set.range (regroup L))) (htgt.inter_of_right Set.univ)
  rw [sum_range b L hf, ← expansion hs ht hdim ih b X h hr, finsum_mem_univ,
    sigma_finsum _ htgt] at he
  exact he

include hs ht hdim ih h hr hf L in
theorem regroup_iff : properCoordinate A.C a = classSum b X ↔ unmatched b L = 0 := by
  rw [← regroup_identity b L hf hs ht hdim ih h hr, eq_comm, add_eq_left]

include hs ht hdim ih h hr hf in
/-- Expansion (6.2) over the global classes meeting the proper fibre. -/
theorem grouped (hc : Covers L) : properCoordinate A.C a = classSum b X :=
  (regroup_iff b L hf hs ht hdim ih h hr).mpr (unmatched_zero b L hc)

end Langlands.Stabilization.Geometric.Descent.ProperRow
