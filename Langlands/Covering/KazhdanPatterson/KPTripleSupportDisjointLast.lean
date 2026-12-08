import Langlands.Covering.KazhdanPatterson.KPTripleSupportMatrix
import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalPairSupport

/-! # The Jacquet support criterion with a disjoint last block -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

/-- Every weak cuspidal support of `X` is disjoint from every weak cuspidal support of `Y`.
The representations may have different ranks. -/
def KPDisjointWeakCuspidalSupports {a b : ℕ} (X : 𝓡 a) (Y : 𝓡 b) : Prop :=
  ∀ S T : Multiset (KPWeakClass hn K H c D ε),
    IsKPWeakCuspidalSupport hn hA K H c D ε X S →
    IsKPWeakCuspidalSupport hn hA K H c D ε Y T → ∀ v ∈ S, v ∉ T

/-- Disjointness of weak cuspidal supports is symmetric. -/
theorem KPDisjointWeakCuspidalSupports.symm {a b : ℕ} {X : 𝓡 a} {Y : 𝓡 b}
    (h : KPDisjointWeakCuspidalSupports (hn := hn) (hA := hA) X Y) :
    KPDisjointWeakCuspidalSupports (hn := hn) (hA := hA) Y X :=
  fun _ _ hT hS v hvT hvS => h _ _ hS hT v hvS hvT

/-- A support matrix entry is zero if its row and column factors have disjoint weak cuspidal
supports. -/
theorem IsKPSupportMatrix.entry_eq_zero_of_disjoint {N : ℕ} {B : BlockShape N}
    {π : ∀ i : Fin B.length, 𝓡 (B.size i)}
    {P : Fin B.length → Fin B.length → Multiset (KPWeakClass hn K H c D ε)}
    (hP : IsKPSupportMatrix hn hA K H c D ε B π P) (i j : Fin B.length)
    (h : KPDisjointWeakCuspidalSupports (hn := hn) (hA := hA) (π i) (π j)) :
    P i j = 0 :=
  Multiset.eq_zero_of_forall_notMem fun v hv =>
    h _ _ (hP.2.1 i) (hP.1 j) v
      (Multiset.mem_sum.2 ⟨j, Finset.mem_univ _, hv⟩)
      (Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, hv⟩)

/-- A support matrix for `(X, Y, Z)` is diagonal if `Z` has weak cuspidal supports disjoint from
both `X` and `Y`, the weak cuspidal support of `X` is unique, and a class absent from the support
of `X` lies in every Jacquet head of `Y`. -/
theorem IsKPSupportMatrix.triple_eq_zero_of_disjoint_last {N a b d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (h : a + b + d = N)
    {X : 𝓡 a} {Y : 𝓡 b} {Z : 𝓡 d}
    {P : Fin 3 → Fin 3 → Multiset (KPWeakClass hn K H c D ε)}
    (hP : IsKPSupportMatrix hn hA K H c D ε (BlockShape.ofTriple a b d ha hb hd h)
      (blockTripleFamily (T := fun s => 𝓡 s) ha hb hd h X Y Z) P)
    (hXZ : KPDisjointWeakCuspidalSupports (hn := hn) (hA := hA) X Z)
    (hYZ : KPDisjointWeakCuspidalSupports (hn := hn) (hA := hA) Y Z)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hX : ∀ T, IsKPWeakCuspidalSupport hn hA K H c D ε X T → T = S)
    {v : KPWeakClass hn K H c D ε} (hv : KPAvoidsWeakClass hn hA K H c D ε X v)
    (hY : KPJacquetHeadContains hn hA K H c D ε Y v) :
    ∀ i j, i ≠ j → P i j = 0 := by
  have h02 := hP.entry_eq_zero_of_disjoint (0 : Fin 3) (2 : Fin 3) hXZ
  have h12 := hP.entry_eq_zero_of_disjoint (1 : Fin 3) (2 : Fin 3) hYZ
  have h20 := hP.entry_eq_zero_of_disjoint (2 : Fin 3) (0 : Fin 3) hXZ.symm
  have h21 := hP.entry_eq_zero_of_disjoint (2 : Fin 3) (1 : Fin 3) hYZ.symm
  have h10 : P (1 : Fin 3) 0 = 0 := by
    by_contra hnz
    have hfilter : Finset.univ.filter (· ≤ (0 : Fin 3)) = {0} := by decide
    have hne : ∑ j ∈ Finset.univ.filter (· ≤ (0 : Fin 3)), P 1 j ≠ 0 := by
      simpa only [hfilter, Finset.sum_singleton] using hnz
    have hm : v ∈ ∑ j ∈ Finset.univ.filter (· ≤ (0 : Fin 3)), P 1 j :=
      hP.mem_head (1 : Fin 3) (0 : Fin 3) hY hne
    rw [hfilter, Finset.sum_singleton] at hm
    exact hv _ (hP.1 (0 : Fin 3)) (Multiset.mem_sum.2 ⟨(1 : Fin 3), Finset.mem_univ _, hm⟩)
  have hrow := hX _ (hP.2.1 (0 : Fin 3))
  have hcol := hX _ (hP.1 (0 : Fin 3))
  have hsum : (∑ j : Fin 3, P 0 j) = (∑ i : Fin 3, P i 0) := hrow.trans hcol.symm
  simp only [Fin.sum_univ_three, h02, h10, h20, add_zero] at hsum
  have h01 : P (0 : Fin 3) 1 = 0 := add_left_cancel (hsum.trans (add_zero _).symm)
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact h01
    | exact h02
    | exact h10
    | exact h12
    | exact h20
    | exact h21

/-- In the situation of `IsKPSupportMatrix.triple_eq_zero_of_disjoint_last`, any tensor product
of three irreducible factors has multiplicity one in the Jacquet module of its normalized
induction, along the inducing parabolic. -/
theorem KPJacquetInductionSupportCriterionFor.tripleMultiplicityOne_of_disjoint_last
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    {N a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (h : a + b + d = N)
    {X : 𝓡 a} {Y : 𝓡 b} {Z : 𝓡 d}
    (hXi : letI := (D a).topology; X.obj.IsIrreducible)
    (hYi : letI := (D b).topology; Y.obj.IsIrreducible)
    (hZi : letI := (D d).topology; Z.obj.IsIrreducible)
    (hXZ : KPDisjointWeakCuspidalSupports (hn := hn) (hA := hA) X Z)
    (hYZ : KPDisjointWeakCuspidalSupports (hn := hn) (hA := hA) Y Z)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hX : ∀ T, IsKPWeakCuspidalSupport hn hA K H c D ε X T → T = S)
    {v : KPWeakClass hn K H c D ε} (hv : KPAvoidsWeakClass hn hA K H c D ε X v)
    (hY : KPJacquetHeadContains hn hA K H c D ε Y v)
    (ω : Subgroup.center (𝒢 N).Extension →* ℂˣ) :
    IsKPProductJacquetMultiplicityOne hn hA K H c D ε (BlockShape.ofTriple a b d ha hb hd h)
      (Nat.succ_pos 2) (blockTripleFamily (T := fun s => 𝓡 s) ha hb hd h X Y Z) ω :=
  fun m τ hτ =>
    (hcrit N _ _ _ (blockTripleFamily_isIrreducible ha hb hd h hXi hYi hZi) m ω τ hτ
      fun _ hP => hP.triple_eq_zero_of_disjoint_last ha hb hd h hXZ hYZ hX hv hY).1

end Langlands.KazhdanPatterson
