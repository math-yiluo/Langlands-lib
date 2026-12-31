import Langlands.Endoscopy.CoTempered.StarTableInduction
import Langlands.Endoscopy.Classification.TraceScalarProof
import Langlands.Representation.Filtration.MultiplicityIndependenceProof

/-! # Induction counts have finite support and are independent of the series -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General
open scoped Classical
universe t v k i g r o w u

#check StarTableInductionStatement

namespace StarTableInduction
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w}

private theorem same {G H M : Index (Quadratic V)} (h : G.SameFamily M)
    (h' : H.SameFamily M) (deg : G.degree = H.degree) : G = H := by
  have rel : G.SameFamily H := by
    cases G <;> cases H <;> cases M <;> simp_all [Index.SameFamily]
  cases G <;> cases H <;> simp_all [Index.SameFamily, Index.degree]

/-- For a fixed residual group and GL rank, at most one ambient group in
the tower has a selected Levi. -/
theorem upper (D : TableJacquetData B E W) (tower : D.Tower) {H M H' : B.C.G} {n : ℕ}
    (h : D.levi H n H' ≠ none) (k : D.levi M n H' ≠ none) : H = M := by
  apply B.unique
  apply same (tower.family _ _ _ h) (tower.family _ _ _ k)
  rw [tower.degree _ _ _ h,tower.degree _ _ _ k]

set_option maxHeartbeats 1000000 in
private theorem fiber {H : B.C.G} (Y : SmoothRep.{0,g,max g r} ℂ (B.Y.group H).X)
    (finite : ∃ (n : ℕ) (s : ObjectRepFiltration Y.obj n), s.HasSimpleFactors) :
    ∃ f : B.S.Irr H →₀ ℕ, ∀ π, HasJordanHolderMultiplicity Y.obj
      ((B.Y.group H).model π).obj (f π) := by
  obtain ⟨n,s,hs⟩ := finite
  let S (j : Fin n) : Set (B.S.Irr H) :=
    {π | Nonempty ((s.gradedRepresentation j).ρ.Equiv ((B.Y.group H).model π).representation)}
  have small (j : Fin n) : (S j).Subsingleton := by
    intro π hπ σ hσ
    obtain ⟨e⟩ := hπ
    obtain ⟨f⟩ := hσ
    exact TraceScalarProof.eq_of_equiv _ π σ ⟨e.symm.trans f⟩
  have fin : (⋃ j, S j).Finite := Set.finite_iUnion fun j => (small j).finite
  let count (π : B.S.Irr H) := s.factorMultiplicity ((B.Y.group H).model π).obj
  have supported : ∀ π, count π ≠ 0 → π ∈ fin.toFinset := by
    intro π ht
    obtain ⟨⟨j,hj⟩,_⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero ht :
      0 < Nat.card {j : Fin n // π ∈ S j})
    exact fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨j,hj⟩)
  exact ⟨Finsupp.onFinset fin.toFinset count supported,fun π => ⟨n,s,hs,rfl⟩⟩

set_option maxHeartbeats 1200000 in
private theorem row (D : TableJacquetData B E W) (ρ : W) (d : ℕ) (tower : D.Tower)
    (finite : D.FiniteInduction ρ d) (q : TableIrr B) :
    ∃ f : TableIrr B →₀ ℕ, ∀ p, D.InductionCount ρ d q p (f p) := by
  obtain ⟨H',τ⟩ := q
  by_cases ok : ∃ H, D.levi H (D.rank ρ) H' ≠ none
  · obtain ⟨H,hH⟩ := ok
    obtain ⟨L,hL⟩ := Option.ne_none_iff_exists'.mp hH
    obtain ⟨f,hf⟩ := fiber (B := B) (H := H) (L.induced (D.seg ρ d) τ) (finite _ _ _ hL τ)
    refine ⟨f.embDomain (tableFiber B H),?_⟩
    rintro ⟨M,π⟩
    by_cases h : M = H
    · subst M
      change D.InductionCount ρ d ⟨H',τ⟩ ⟨H,π⟩ ((f.embDomain (tableFiber B H)) (tableFiber B H π))
      rw [Finsupp.embDomain_apply_self]
      simp only [TableJacquetData.InductionCount,hL]
      exact hf π
    · have hn : D.levi M (D.rank ρ) H' = none :=
        Classical.byContradiction fun ne => h (upper D tower ne hH)
      simp only [TableJacquetData.InductionCount,hn]
      apply Finsupp.embDomain_of_notMem_range
      rintro ⟨b,hb⟩
      exact h (congrArg Sigma.fst hb).symm
  · push Not at ok
    refine ⟨0,?_⟩
    rintro ⟨M,π⟩
    simp [TableJacquetData.InductionCount,ok M]

private theorem unique (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
    {I J : Module.End ℕ (TableIrr B →₀ ℕ)} (hi : D.ActualInduction ρ d I)
    (hj : D.ActualInduction ρ d J) : I = J := by
  have basis (q : TableIrr B) : I (Finsupp.single q 1) = J (Finsupp.single q 1) := by
    ext p
    have a := hi q p
    have b := hj q p
    cases h : D.levi p.1 (D.rank ρ) q.1 with
    | none =>
      simp only [TableJacquetData.InductionCount,h] at a b
      exact a.trans b.symm
    | some L =>
      simp only [TableJacquetData.InductionCount,h] at a b
      exact HasJordanHolderMultiplicity.unique a b
  apply LinearMap.ext
  intro v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single q n => rw [← Finsupp.smul_single_one, map_smul, map_smul, basis]

end StarTableInduction

set_option maxHeartbeats 1000000 in
theorem starTableInduction : StarTableInductionStatement.{t,v,k,i,g,r,o,w,u} := by
  intro V _ _ K B E _ _ W D ρ d tower finite
  choose f hf using StarTableInduction.row D ρ d tower finite
  let I := Finsupp.linearCombination ℕ f
  have actual : D.ActualInduction ρ d I := by
    intro q p
    unfold I
    rw [Finsupp.linearCombination_single,one_smul]
    exact hf q p
  exact ⟨I,actual,fun J hJ => StarTableInduction.unique D ρ d hJ actual⟩

end Langlands.Endoscopy.CoTempered
