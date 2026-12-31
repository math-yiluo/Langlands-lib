import Langlands.Endoscopy.CoTempered.StarTableCommutation
import Langlands.Endoscopy.CoTempered.StarTableInductionProof
import Langlands.Endoscopy.CoTempered.StarTableLiftProof
import Langlands.Endoscopy.CoTempered.StarExactCountsProof

/-! # Comparing the Jacquet module of an induction with its table expansion -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear StarTableQuotient
open scoped Classical
universe t v k i g r o w u

namespace StarTableCommutation

section Linear
variable {U S : Type*} (F : Module.End ℕ (U →₀ ℕ)) (p : U)

/-- Expand one coefficient using the columns of an operator. -/
private theorem entry (v : U →₀ ℕ) :
    Finsupp.linearCombination ℕ (fun q => F (Finsupp.single q 1) p) v = F v p := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,Finsupp.add_apply,hx,hy]
  | single q n =>
    rw [Finsupp.linearCombination_single,← Finsupp.smul_single_one (a := q) (b := n),
      map_smul,Finsupp.smul_apply]

/-- Only the columns indexed by the image of `e` contribute to the selected coefficient. -/
private theorem restrict (e : S ↪ U) (other : ∀ q, q ∉ Set.range e → F (Finsupp.single q 1) p = 0)
    (v : U →₀ ℕ) :
    Finsupp.linearCombination ℕ (fun a => F (Finsupp.single (e a) 1) p)
      (Finsupp.lcomapDomain (R := ℕ) e e.injective v) = F v p := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,Finsupp.add_apply,hx,hy]
  | single q n =>
    by_cases h : q ∈ Set.range e
    · obtain ⟨a,rfl⟩ := h
      rw [Finsupp.lcomapDomain_apply,Finsupp.comapDomain_single,Finsupp.linearCombination_single,
        ← Finsupp.smul_single_one (a := e a) (b := n),map_smul,Finsupp.smul_apply]
    · have hz : Finsupp.lcomapDomain (R := ℕ) e e.injective (Finsupp.single q n) = 0 := by
        ext a
        change Finsupp.single q n (e a) = 0
        exact Finsupp.single_eq_of_ne (fun he => h ⟨a,he⟩)
      rw [hz,map_zero,← Finsupp.smul_single_one,map_smul,Finsupp.smul_apply,other q h,smul_zero]

/-- A nonzero composite entry has an intermediate label with both entries nonzero. -/
private theorem route {v : U →₀ ℕ} (h : F v p ≠ 0) :
    ∃ q, v q ≠ 0 ∧ F (Finsupp.single q 1) p ≠ 0 := by
  rw [← entry F p, Finsupp.linearCombination_apply] at h
  obtain ⟨q, hq, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  change v q * F (Finsupp.single q 1) p ≠ 0 at hn
  exact ⟨q, Finsupp.mem_support_iff.mp hq, right_ne_zero_of_mul hn⟩

end Linear

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} {D : TableJacquetData B E W} {ρ : W} {d : ℕ}
    {jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)} {I : Module.End ℕ (TableIrr B →₀ ℕ)}

private theorem down (hj : D.Actual jac) {q p : TableIrr B}
    (h : jac ρ d (Finsupp.single p 1) q ≠ 0) : D.levi p.1 (D.rank ρ) q.1 ≠ none := by
  intro e
  have a := hj ρ d p q
  simp only [TableJacquetData.Count,e] at a
  exact h a

private theorem up (hi : D.ActualInduction ρ d I) {q p : TableIrr B}
    (h : I (Finsupp.single q 1) p ≠ 0) : D.levi p.1 (D.rank ρ) q.1 ≠ none := by
  intro e
  have a := hi q p
  simp only [TableJacquetData.InductionCount,e] at a
  exact h a

set_option maxHeartbeats 1800000 in
/-- Compute the Jacquet multiplicity of the actual induction via its simple factors. -/
private theorem projected (tower : D.Tower) (finite : D.FiniteInduction ρ d)
    (hj : D.Actual jac) (hi : D.ActualInduction ρ d I) {H H' : B.C.G}
    {L : TableLevi B E H H' (D.rank ρ)} (hl : D.levi H (D.rank ρ) H' = some L)
    (compact : Jacquet.Localization.IsLimitOfCompactSubgroups L.U)
    (τ σ : B.S.Irr H') (adm : (L.induced (D.seg ρ d) τ).IsAdmissible) :
    L.Multiplicity (L.induced (D.seg ρ d) τ) (D.seg ρ d) ((B.Y.group H').model σ)
      (jac ρ d (I (Finsupp.single ⟨H',τ⟩ 1)) ⟨H',σ⟩) := by
  let _ := LocalGroup.isNonarchimedean (B.Y.group H)
  let e := tableFiber B H
  let J := jac ρ d
  let q : TableIrr B := ⟨H',τ⟩
  let p : TableIrr B := ⟨H',σ⟩
  let A := L.induced (D.seg ρ d) τ
  let v := I (Finsupp.single q 1)
  let f := Finsupp.lcomapDomain (R := ℕ) e e.injective v
  let w := fun a => J (Finsupp.single (e a) 1) p
  have other (x : TableIrr B) (hx : x ∉ Set.range e) : J (Finsupp.single x 1) p = 0 := by
    by_contra h
    have eq : x.1 = H :=
      StarTableInduction.upper D tower (down hj h) (by rw [show p.1 = H' from rfl,hl]; simp)
    obtain ⟨M,b⟩ := x
    change M = H at eq
    subst M
    exact hx ⟨b,rfl⟩
  have length : A.HasFiniteLength := by
    obtain ⟨n,z,hs⟩ := finite H H' L hl τ
    exact LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength
      (show HasCompositionSeriesLength A.obj n from ⟨z,hs⟩)
  have eq : Finsupp.linearCombination ℕ w f = J v p := restrict J p e other v
  let target := Rep.of (tensor L (D.seg ρ d) ((B.Y.group H').model σ))
  change HasJordanHolderMultiplicity ((jacquetFunctor L.decomp L.closed).obj A).obj target (J v p)
  rw [← eq]
  apply starExactCounts (B.Y.group H) (jacquetFunctor L.decomp L.closed)
    (jacquetFunctor_preservesShortExact L.decomp L.closed compact) A target adm length f w
  · intro π
    have a := hi ⟨H',τ⟩ ⟨H,π⟩
    simp only [TableJacquetData.InductionCount,hl] at a
    exact a
  · intro π _
    have a := hj ρ d ⟨H,π⟩ ⟨H',σ⟩
    simp only [TableJacquetData.Count,hl] at a
    exact a

set_option maxHeartbeats 1800000 in
/-- Compare the exact-functor count with the projected geometric count on a single column. -/
private theorem basis (tower : D.Tower) (finite : D.FiniteInduction ρ d)
    (counts : D.ProjectedCount ρ d) (hj : D.Actual jac) (hi : D.ActualInduction ρ d I)
    (q : TableIrr B) : jac ρ d (I (Finsupp.single q 1)) =
      I (jac ρ d (Finsupp.single q 1)) + Finsupp.single q 1 := by
  obtain ⟨H',τ⟩ := q
  ext ⟨M,σ⟩
  rw [Finsupp.add_apply]
  by_cases eq : M = H'
  · subst M
    obtain ⟨H,L,hl,compact,adm,geom⟩ := counts H' τ
    have a := projected tower finite hj hi hl compact τ σ adm
    have b := geom σ (jac ρ d (Finsupp.single ⟨H',τ⟩ 1))
      (fun x => I (Finsupp.single x 1) ⟨H',σ⟩) (hj _ _ _) (fun x _ => hi x _)
    rw [entry] at b
    have e := HasJordanHolderMultiplicity.unique a b
    simpa [Finsupp.single_apply] using e
  · have a : jac ρ d (I (Finsupp.single ⟨H',τ⟩ 1)) ⟨M,σ⟩ = 0 := by
      by_contra h
      obtain ⟨p,hp,hq⟩ := route _ _ h
      exact eq (tower.unique _ _ _ _ (down hj hq) (up hi hp))
    have b : I (jac ρ d (Finsupp.single ⟨H',τ⟩ 1)) ⟨M,σ⟩ = 0 := by
      by_contra h
      obtain ⟨p,hp,hq⟩ := route _ _ h
      exact eq (StarTableInduction.upper D tower (up hi hq) (down hj hp))
    rw [a,b,Finsupp.single_eq_of_ne (fun e => eq (congrArg Sigma.fst e)),zero_add]

end StarTableCommutation

set_option maxHeartbeats 1000000 in
/-- The projected count gives commutation, and Frobenius reciprocity gives lifting
for the same actual induction operator at the specified supercuspidal segment. -/
theorem starTableCommutation : StarTableCommutationStatement.{t,v,k,i,g,r,o,w,u} := by
  intro V _ _ K B E _ T
  let _ := T.topology
  intro W D ρ d tower finite counts hn hs hc hl jac hj
  obtain ⟨I,hi,_⟩ := starTableInduction D ρ d tower finite
  refine ⟨I,hi,?_,starTableLift T D ρ d hn hs hc hl jac I hj hi⟩
  have comm : jac ρ d * I = I * jac ρ d + 1 := by
    apply Finsupp.lhom_ext'
    intro q
    exact LinearMap.ext_ring (StarTableCommutation.basis tower finite counts hj hi q)
  exact fun v => LinearMap.congr_fun comm v

end Langlands.Endoscopy.CoTempered
