import Langlands.Covering.KazhdanPatterson.KPProductExchangeStep
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixDiagonal
import Langlands.Covering.KazhdanPatterson.KPProductMultiplicityOneProof

/-! # Diagonal support matrices for a cuspidal, a disjoint factor and a segment representation

Let `x`, `y`, `z` be irreducible genuine representations of the covers of `GL_a`, `GL_b` and
`GL_t`. Suppose that every weak cuspidal support of `x` is a single class `{u}`, that every weak
cuspidal support of `y` is one fixed multiset `S` containing neither `u` nor a second class
`v ≠ u`, and that `v` lies in every weak cuspidal support of `z` and of the first factor of every
irreducible two-block Jacquet subquotient of `z` (`KPJacquetHeadContains`). Then every support
matrix of the three-block family `(x, y, z)` is diagonal
(`IsKPSupportMatrix.triple_eq_zero_of_ne`), and the support criterion gives multiplicity one of
`(x ⊗ y ⊗ z)_ω` in the Jacquet module of its normalized induction
(`KPJacquetInductionSupportCriterionFor.tripleMultiplicityOne`).

In the peeling case of Lapid and Mínguez, Appendix A, Lemma A.7, the second factor is the grouped
product `Z(⁻A) × Z(B)` and Lemma A.8 is applied to two factors. The lemmas here give instead a
three-block multiplicity-one criterion for the separate factors, under an additional hypothesis.
For segments `A = [a, e]_ρ` and `B` take `x = ρν_ρ^a` (with `ν_ρ = ν ^ s_ρ`), `y = Z([a + 1, e]_ρ)`
and `z = Z(B)`, `u` the class of `ρν_ρ^a` and `v` the class of the first member of `B`. The
hypotheses ask that the first member of `B` is not weakly equivalent to `ρν_ρ^a` and, beyond the
conditions of Lemma A.7, is not weakly equivalent to any member of `[a + 1, e]_ρ`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Combinatorics

/-- A `3 × 3` matrix of multisets whose zeroth row and column sum to `{u}`, whose first row and
column sum to `S`, and whose second row has `v` in every nonzero head `P 2 0` and `P 2 0 + P 2 1`
is diagonal, provided `u ≠ v` and neither `u` nor `v` lies in `S`. -/
theorem tripleMatrix_eq_zero_of_ne {α : Type*} (P : Fin 3 → Fin 3 → Multiset α) {u v : α}
    {S : Multiset α} (huv : u ≠ v) (hu : u ∉ S) (hv : v ∉ S)
    (hc0 : ∑ i, P i 0 = {u}) (hr0 : ∑ j, P 0 j = {u})
    (hc1 : ∑ i, P i 1 = S) (hr1 : ∑ j, P 1 j = S)
    (hcut0 : ∑ j ∈ Finset.univ.filter (· ≤ (0 : Fin 3)), P 2 j ≠ 0 →
      v ∈ ∑ j ∈ Finset.univ.filter (· ≤ (0 : Fin 3)), P 2 j)
    (hcut1 : ∑ j ∈ Finset.univ.filter (· ≤ (1 : Fin 3)), P 2 j ≠ 0 →
      v ∈ ∑ j ∈ Finset.univ.filter (· ≤ (1 : Fin 3)), P 2 j) :
    ∀ i j, i ≠ j → P i j = 0 := by
  have hf0 : Finset.univ.filter (· ≤ (0 : Fin 3)) = {0} := by decide
  have hf1 : Finset.univ.filter (· ≤ (1 : Fin 3)) = {0, 1} := by decide
  rw [hf0, Finset.sum_singleton] at hcut0
  rw [hf1, Finset.sum_pair (by decide)] at hcut1
  rw [Fin.sum_univ_three] at hc0 hr0 hc1 hr1
  have h20 : P 2 0 = 0 := by
    by_contra hne
    have hmem : v ∈ P 0 0 + P 1 0 + P 2 0 := Multiset.mem_add.mpr (Or.inr (hcut0 hne))
    rw [hc0, Multiset.mem_singleton] at hmem
    exact huv hmem.symm
  have h10 : P 1 0 = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun w hw => ?_
    have hw₁ : w ∈ P 0 0 + P 1 0 + P 2 0 :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hw)))
    have hw₂ : w ∈ P 1 0 + P 1 1 + P 1 2 :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hw)))
    rw [hc0, Multiset.mem_singleton] at hw₁
    rw [hr1, hw₁] at hw₂
    exact hu hw₂
  have h00 : P 0 0 = {u} := by
    rw [h10, h20, add_zero, add_zero] at hc0
    exact hc0
  have hcard := congrArg Multiset.card hr0
  rw [h00, Multiset.card_add, Multiset.card_add, Multiset.card_singleton] at hcard
  have h01 : P 0 1 = 0 := Multiset.card_eq_zero.mp (by omega)
  have h02 : P 0 2 = 0 := Multiset.card_eq_zero.mp (by omega)
  have h21 : P 2 1 = P 1 2 := by
    rw [h01, zero_add] at hc1
    rw [h10, zero_add] at hr1
    exact add_left_cancel (hc1.trans hr1.symm)
  have h12 : P 1 2 = 0 := by
    by_contra hne
    rw [h20, zero_add, h21] at hcut1
    have hmem : v ∈ P 1 0 + P 1 1 + P 1 2 := Multiset.mem_add.mpr (Or.inr (hcut1 hne))
    rw [hr1] at hmem
    exact hv hmem
  rw [h12] at h21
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

end Combinatorics

section HeadContains

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- A weak equivalence class `v` lies in every head of `π`, a representation of the cover of
`GL_s(F)`:

* `v` lies in every weak cuspidal support of `π` (the one-block composition `(s)`);
* for every composition `(b, t)` of `s` with two positive parts and every subquotient `σ` of the
  normalized Jacquet module of `π` along `(b, t)` that is a metaplectic tensor product
  `(σ₁ ⊗ σ₂)_ω` of irreducible representations `σ₁` and `σ₂`, `v` lies in every weak cuspidal
  support of `σ₁`. -/
def KPJacquetHeadContains {s : ℕ}
    (π : KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε)
    (v : KPWeakClass hn K H c D ε) : Prop :=
  (∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε π S → v ∈ S) ∧
    ∀ (b t : ℕ) (hb : 0 < b) (ht : 0 < t) (h : b + t = s)
      (σ : KPGenuineLeviSmoothRep.{u, u} (𝒢 s) (D s).topology ε
        (BlockShape.ofPair b t hb ht h)),
      (letI := (D s).topology;
        σ.obj.IsSubquotient
          ((kpNormalizedJacquet (𝒢 s) (D s) hn ε (BlockShape.ofPair b t hb ht h)).obj π).obj) →
      ∀ (σ₁ : KPGenuineSmoothRep.{u, u} (𝒢 b) (D b).topology ε)
        (σ₂ : KPGenuineSmoothRep.{u, u} (𝒢 t) (D t).topology ε),
        (letI := (D b).topology; σ₁.obj.IsIrreducible) →
        (letI := (D t).topology; σ₂.obj.IsIrreducible) →
        ∀ (m : NormalizedTwoCocycle.MapData
            (blockLeviCocycle (BlockShape.ofPair b t hb ht h)
              (fun i => K ((BlockShape.ofPair b t hb ht h).size i)) H c)
            (𝒢 s) (MonoidHom.id (rootsOfUnity n F))
            ((BlockShape.ofPair b t hb ht h).leviEmbedding F))
          (ω : Subgroup.center (𝒢 s).Extension →* ℂˣ),
          IsGenuineMetaplecticTensorProduct (BlockShape.ofPair b t hb ht h) n (𝒢 s) hn (D s) ε
              (fun i => K ((BlockShape.ofPair b t hb ht h).size i)) H c m hA
              (fun i => D ((BlockShape.ofPair b t hb ht h).size i)) Nat.zero_lt_two
              (blockPairFamily
                (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
                hb ht h σ₁ σ₂) ω σ →
            ∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε σ₁ S → v ∈ S

end HeadContains

section Support

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
/-- Genuine smooth representations of the cover of `GL_s(F)`. -/
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

/-- In a support matrix, if a class `v` lies in every head of the row representation `π i`
(`KPJacquetHeadContains`), then `v` lies in every nonzero head `∑ j ≤ j₀, P i j` of the row `i`.
If the tail `∑ j > j₀, P i j` is zero, the head is the whole row sum, a weak cuspidal support of
`π i`; otherwise the cut of the row after `j₀` comes from an irreducible Jacquet subquotient
`(σ₁ ⊗ σ₂)_ω` of `π i`, and the head is a weak cuspidal support of `σ₁`. -/
theorem IsKPSupportMatrix.mem_head {r : ℕ} {B : BlockShape r}
    {π : ∀ i : Fin B.length, 𝓡 (B.size i)}
    {P : Fin B.length → Fin B.length → Multiset (KPWeakClass hn K H c D ε)}
    (hP : IsKPSupportMatrix hn hA K H c D ε B π P) (i j₀ : Fin B.length)
    {v : KPWeakClass hn K H c D ε} (hv : KPJacquetHeadContains hn hA K H c D ε (π i) v)
    (hne : ∑ j ∈ Finset.univ.filter (· ≤ j₀), P i j ≠ 0) :
    v ∈ ∑ j ∈ Finset.univ.filter (· ≤ j₀), P i j := by
  have hrow := hP.2.1 i
  have hsum : ∑ j ∈ Finset.univ.filter (· ≤ j₀), P i j +
      ∑ j ∈ Finset.univ.filter (j₀ < ·), P i j = ∑ j, P i j := by
    rw [add_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (j₀ < ·)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp [not_lt]
  by_cases htail : ∑ j ∈ Finset.univ.filter (j₀ < ·), P i j = 0
  · have h := hv.1 _ hrow
    rw [← hsum, htail, add_zero] at h
    exact h
  · have hrowpos := hrow.fst_pos
    rw [← hsum] at hrowpos
    have hb := sum_fst_pos_of_ne_zero
      (fun x hx => hrowpos x (Multiset.mem_add.mpr (Or.inl hx))) hne
    have ht := sum_fst_pos_of_ne_zero
      (fun x hx => hrowpos x (Multiset.mem_add.mpr (Or.inr hx))) htail
    have hsz : ((∑ j ∈ Finset.univ.filter (· ≤ j₀), P i j).map Sigma.fst).sum +
        ((∑ j ∈ Finset.univ.filter (j₀ < ·), P i j).map Sigma.fst).sum = B.size i := by
      have h := hrow.sum_fst_eq
      rw [← hsum] at h
      exact ((congrArg Multiset.sum (Multiset.map_add _ _ _)).trans
        (Multiset.sum_add _ _)).symm.trans h
    have hsplit := hP.2.2 i j₀ _ _ hb ht hsz rfl rfl
    have hspec := hsplit.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    exact hv.2 _ _ hb ht hsz _ hspec.2.2.1 _ _ hspec.1 hspec.2.1 _ _ hspec.2.2.2.1 _
      hspec.2.2.2.2.1

/-- Every support matrix of the three-block family `(x, y, z)` is diagonal when every weak
cuspidal support of `x` is `{u}`, every weak cuspidal support of `y` is a fixed multiset `S`
containing neither `u` nor `v`, `u ≠ v`, and `v` lies in every head of `z`. The zeroth column
sums to `{u}`; its entry in the second row is a nonzero head of that row only if `v = u`, and its
entry in the first row lies in `S`; so the zeroth row and column are `({u}, 0, 0)`. The first row
and column then share their diagonal entry and the sum `S`, so `P 1 2 = P 2 1`; if this entry is
nonzero, it is the head of the second row after the first column, so it contains `v`, while it
lies in `S`. -/
theorem IsKPSupportMatrix.triple_eq_zero_of_ne {N a b t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (h : a + b + t = N) {x : 𝓡 a} {y : 𝓡 b} {z : 𝓡 t}
    {P : Fin (BlockShape.ofTriple a b t ha hb ht h).length →
      Fin (BlockShape.ofTriple a b t ha hb ht h).length → Multiset (KPWeakClass hn K H c D ε)}
    (hP : IsKPSupportMatrix hn hA K H c D ε (BlockShape.ofTriple a b t ha hb ht h)
      (blockTripleFamily (T := fun s => 𝓡 s) ha hb ht h x y z) P)
    {u v : KPWeakClass hn K H c D ε} {S : Multiset (KPWeakClass hn K H c D ε)}
    (huv : u ≠ v) (hu : u ∉ S) (hv : v ∉ S)
    (hx : ∀ T, IsKPWeakCuspidalSupport hn hA K H c D ε x T → T = {u})
    (hy : ∀ T, IsKPWeakCuspidalSupport hn hA K H c D ε y T → T = S)
    (hz : KPJacquetHeadContains hn hA K H c D ε z v) :
    ∀ i j, i ≠ j → P i j = 0 :=
  tripleMatrix_eq_zero_of_ne P huv hu hv (hx _ (hP.1 (0 : Fin 3))) (hx _ (hP.2.1 (0 : Fin 3)))
    (hy _ (hP.1 (1 : Fin 3))) (hy _ (hP.2.1 (1 : Fin 3)))
    (hP.mem_head (2 : Fin 3) (0 : Fin 3) hz) (hP.mem_head (2 : Fin 3) (1 : Fin 3) hz)

/-- Under the support criterion, a metaplectic tensor product `(x ⊗ y ⊗ z)_ω` of irreducible
representations as in `IsKPSupportMatrix.triple_eq_zero_of_ne` occurs with Jordan–Hölder
multiplicity one in the normalized Jacquet module along the shape `(a, b, t)` of its normalized
induction. -/
theorem KPJacquetInductionSupportCriterionFor.tripleMultiplicityOne
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    {N a b t : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (h : a + b + t = N)
    {x : 𝓡 a} {y : 𝓡 b} {z : 𝓡 t}
    (hxi : letI := (D a).topology; x.obj.IsIrreducible)
    (hyi : letI := (D b).topology; y.obj.IsIrreducible)
    (hzi : letI := (D t).topology; z.obj.IsIrreducible)
    {u v : KPWeakClass hn K H c D ε} {S : Multiset (KPWeakClass hn K H c D ε)}
    (huv : u ≠ v) (hu : u ∉ S) (hv : v ∉ S)
    (hx : ∀ T, IsKPWeakCuspidalSupport hn hA K H c D ε x T → T = {u})
    (hy : ∀ T, IsKPWeakCuspidalSupport hn hA K H c D ε y T → T = S)
    (hz : KPJacquetHeadContains hn hA K H c D ε z v)
    (ω : Subgroup.center (𝒢 N).Extension →* ℂˣ) :
    IsKPProductJacquetMultiplicityOne hn hA K H c D ε (BlockShape.ofTriple a b t ha hb ht h)
      (by simp) (blockTripleFamily (T := fun s => 𝓡 s) ha hb ht h x y z) ω :=
  fun m τ hτ => (hcrit N _ _ _ (blockTripleFamily_isIrreducible ha hb ht h hxi hyi hzi) m ω τ
    hτ fun _ hP => hP.triple_eq_zero_of_ne ha hb ht h huv hu hv hx hy hz).1

end Support

end Langlands.KazhdanPatterson
