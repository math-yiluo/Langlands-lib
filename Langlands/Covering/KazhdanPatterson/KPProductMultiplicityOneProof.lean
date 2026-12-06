import Langlands.Covering.KazhdanPatterson.KPJacquetMultiplicityCombinatorics
import Langlands.Covering.KazhdanPatterson.KPJacquetInductionSupportCriterionProof
import Langlands.Covering.KazhdanPatterson.KPInductionSocleCosocleProof
import Langlands.Covering.KazhdanPatterson.KPProductMultiplicityOneStatement

/-! # Multiplicity one for products of genuine representations

Kaplan, Lapid and Zou, Lemma 5.8 (`KPProductMultiplicityOneStatement`). The tail condition forces
every support matrix to be diagonal (`IsKPSupportMatrix.eq_zero_of_ne`). The support criterion
then gives Jacquet multiplicity one, which implies the socle and cosocle conclusions. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- A lower triangular square matrix of natural numbers whose `i`-th row sum equals its `i`-th
column sum for every `i` is diagonal. -/
private theorem nat_matrix_eq_zero_of_lower {k : ℕ} (a : Fin k → Fin k → ℕ) (size : Fin k → ℕ)
    (hrow : ∀ i, ∑ j, a i j = size i) (hcol : ∀ j, ∑ i, a i j = size j)
    (hup : ∀ i j, i < j → a i j = 0) : ∀ i j, i ≠ j → a i j = 0 := by
  have htail (i : Fin k) :
      jacquetSupportTail (fun i j => Multiset.replicate (a i j) ()) i = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    show Multiset.replicate (a i j) () = 0
    rw [hup i j (Finset.mem_filter.mp hj).2, Multiset.replicate_zero]
  have h := jacquetSupportChunks_eq_diagonal (α := Unit)
    (fun i => Multiset.replicate (size i) ()) (fun i j => Multiset.replicate (a i j) ())
    (fun i => by
      rw [← hrow i]
      exact (map_sum (Multiset.replicateAddMonoidHom ()) (fun j => a i j) Finset.univ).symm)
    (fun j => by
      rw [← hcol j]
      exact (map_sum (Multiset.replicateAddMonoidHom ()) (fun i => a i j) Finset.univ).symm)
    (fun i hne => absurd (htail i) hne)
  intro i j hij
  simpa [hij] using congrArg Multiset.card (h i j)

/-- A multiset of size-tagged elements of positive sizes and total size zero is empty. -/
private theorem eq_zero_of_sum_fst_eq_zero {α : ℕ → Type*} {M : Multiset (Σ s, α s)}
    (hpos : ∀ x ∈ M, 0 < x.1) (h : (M.map Sigma.fst).sum = 0) : M = 0 := by
  rw [Multiset.sum_eq_zero_iff] at h
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  exact (hpos x hx).ne' (h _ (Multiset.mem_map_of_mem _ hx))

/-- A nonzero multiset of size-tagged elements of positive sizes has positive total size. -/
theorem sum_fst_pos_of_ne_zero {α : ℕ → Type*} {M : Multiset (Σ s, α s)}
    (hpos : ∀ x ∈ M, 0 < x.1) (h : M ≠ 0) : 0 < (M.map Sigma.fst).sum := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
  exact lt_of_lt_of_le (hpos x hx) (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hx))

/-- The total size of a sum of multisets of size-tagged elements. -/
private theorem sum_fst_finsetSum {α : ℕ → Type*} {ι : Type*} (s : Finset ι)
    (M : ι → Multiset (Σ s, α s)) :
    ((∑ i ∈ s, M i).map Sigma.fst).sum = ∑ i ∈ s, ((M i).map Sigma.fst).sum := by
  have h₁ := map_sum (Multiset.mapAddMonoidHom (Sigma.fst : (Σ s, α s) → ℕ)) M s
  have h₂ := map_sum (Multiset.sumAddMonoidHom (M := ℕ)) (fun i => (M i).map Sigma.fst) s
  simp only [Multiset.coe_mapAddMonoidHom, Multiset.coe_sumAddMonoidHom] at h₁ h₂
  rw [h₁, h₂]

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

/-- The sizes of the members of a weak cuspidal support of a representation of the cover of
`GL_s(F)` add up to `s`. -/
theorem IsKPWeakCuspidalSupport.sum_fst_eq {s : ℕ}
    {π : KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε}
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (h : IsKPWeakCuspidalSupport hn hA K H c D ε π S) : (S.map Sigma.fst).sum = s := by
  obtain ⟨C, -, -, -, ρs, hρs, -, -, -, -, rfl⟩ := h
  exact (congrArg Multiset.sum (Multiset.map_map _ _ _)).trans C.sum_eq

/-- Every member of a weak cuspidal support has positive size. -/
theorem IsKPWeakCuspidalSupport.fst_pos {s : ℕ}
    {π : KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε}
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (h : IsKPWeakCuspidalSupport hn hA K H c D ε π S) : ∀ x ∈ S, 0 < x.1 := by
  obtain ⟨C, -, -, -, ρs, hρs, -, -, -, -, rfl⟩ := h
  intro x hx
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
  exact C.positive i

/-- Under the tail condition of Kaplan, Lapid and Zou, Lemma 5.8, every support matrix is
diagonal. A nonzero part of a row `i` to later columns lies in the sum of the column sums of those
columns, which are weak cuspidal supports of the later factors. If the earlier part of the row is
zero, the whole row, a weak cuspidal support of `π i`, lies in that sum; otherwise the split of the
row after column `i` comes from an irreducible Jacquet subquotient `(σ₁ ⊗ σ₂)_ω` of `π i`, and the
later part, a weak cuspidal support of `σ₂`, lies in that sum. Both contradict the tail condition.
The matrix of total sizes is then lower triangular with equal row and column sums, hence
diagonal. -/
theorem IsKPSupportMatrix.eq_zero_of_ne {r : ℕ} {B : BlockShape r}
    {π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε}
    {P : Fin B.length → Fin B.length → Multiset (KPWeakClass hn K H c D ε)}
    (hP : IsKPSupportMatrix hn hA K H c D ε B π P)
    (htail : ∀ (i : Fin B.length) (T : Fin B.length → Multiset (KPWeakClass hn K H c D ε)),
      (∀ j, i < j → IsKPWeakCuspidalSupport hn hA K H c D ε (π j) (T j)) →
      KPJacquetTailAvoids hn hA K H c D ε (π i) (∑ j ∈ Finset.univ.filter (i < ·), T j)) :
    ∀ i j, i ≠ j → P i j = 0 := by
  obtain ⟨hcol, hrow, hsplit⟩ := hP
  have hpos (i j : Fin B.length) : ∀ x ∈ P i j, 0 < x.1 := fun x hx =>
    (hrow i).fst_pos x (Multiset.mem_of_le
      (Finset.single_le_sum (fun l _ => Multiset.zero_le (P i l)) (Finset.mem_univ j)) hx)
  have hright (i : Fin B.length) : ∑ j ∈ Finset.univ.filter (i < ·), P i j = 0 := by
    by_contra hne
    have hT := htail i (fun j => ∑ l, P l j) (fun j _ => hcol j)
    have hle : ∑ j ∈ Finset.univ.filter (i < ·), P i j ≤
        ∑ j ∈ Finset.univ.filter (i < ·), ∑ l, P l j :=
      Finset.sum_le_sum (fun j _ =>
        Finset.single_le_sum (fun l _ => Multiset.zero_le (P l j)) (Finset.mem_univ i))
    have hsum : ∑ j ∈ Finset.univ.filter (· ≤ i), P i j +
        ∑ j ∈ Finset.univ.filter (i < ·), P i j = ∑ j, P i j := by
      rw [add_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·)]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext j
      simp [not_lt]
    by_cases hhead : ∑ j ∈ Finset.univ.filter (· ≤ i), P i j = 0
    · apply hT.1 _ (hrow i)
      rw [← hsum, hhead, zero_add]
      exact hle
    · have hrowpos := (hrow i).fst_pos
      rw [← hsum] at hrowpos
      have hb := sum_fst_pos_of_ne_zero (fun x hx => hrowpos x (Multiset.mem_add.mpr (Or.inl hx))) hhead
      have ht := sum_fst_pos_of_ne_zero (fun x hx => hrowpos x (Multiset.mem_add.mpr (Or.inr hx))) hne
      have hsz : ((∑ j ∈ Finset.univ.filter (· ≤ i), P i j).map Sigma.fst).sum +
          ((∑ j ∈ Finset.univ.filter (i < ·), P i j).map Sigma.fst).sum = B.size i := by
        have h := (hrow i).sum_fst_eq
        rw [← hsum] at h
        exact ((congrArg Multiset.sum (Multiset.map_add _ _ _)).trans
          (Multiset.sum_add _ _)).symm.trans h
      obtain ⟨σ, σ₁, σ₂, m, ω, h₁, h₂, hsq, hten, -, hσ₂⟩ := hsplit i i _ _ hb ht hsz rfl rfl
      exact hT.2 _ _ hb ht hsz σ hsq σ₁ σ₂ h₁ h₂ m ω hten _ hσ₂ hle
  have habove (i j : Fin B.length) (hij : i < j) : P i j = 0 := by
    have h : P i j ≤ ∑ j ∈ Finset.univ.filter (i < ·), P i j :=
      Finset.single_le_sum (fun x _ => Multiset.zero_le (P i x)) (by simp [hij])
    rw [hright i] at h
    exact le_antisymm h (Multiset.zero_le _)
  have hsizes := nat_matrix_eq_zero_of_lower (fun i j => ((P i j).map Sigma.fst).sum) B.size
    (fun i => (sum_fst_finsetSum _ _).symm.trans (hrow i).sum_fst_eq)
    (fun j => (sum_fst_finsetSum _ _).symm.trans (hcol j).sum_fst_eq)
    (fun i j hij => by
      show ((P i j).map Sigma.fst).sum = 0
      rw [habove i j hij]
      rfl)
  intro i j hij
  exact eq_zero_of_sum_fst_eq_zero (hpos i j) (hsizes i j hij)

end Support

/-- The tail condition in Kaplan, Lapid and Zou, Lemma 5.8 makes every support matrix diagonal.
The support criterion gives multiplicity one of `τ` in the Jacquet modules of `i_B(τ)` and `ī_B(τ)`.
The covered forms of Mínguez, Lemma 2.3, give the unique irreducible subrepresentation and quotient. -/
theorem kpProductMultiplicityOne_of_inputs
    (hC : KPJacquetInductionSupportCriterionStatement.{u})
    (hSC : KPInductionSocleCosocleOfJacquetMultiplicityOneStatement.{u}) :
    KPProductMultiplicityOneStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r B hB π hπ m ω τ hτ htail
  have hdiag : ∀ P, IsKPSupportMatrix hn hA K H c D ε B π P → ∀ i j, i ≠ j → P i j = 0 :=
    fun P hP => hP.eq_zero_of_ne htail
  obtain ⟨h₁, h₂⟩ := hC F n hζ hn hA H hH c hc ψ hψ D ε r B hB π hπ m ω τ hτ hdiag
  exact ⟨h₁, (hSC F r n (G r) (D r) hn ε B τ hτ.1).1 h₁,
    (hSC F r n (G r) (D r) hn ε B τ hτ.1).2 h₂⟩

/-- Multiplicity one for products of genuine representations of Kazhdan–Patterson covers
(Kaplan, Lapid and Zou, Lemma 5.8). -/
theorem kpProductMultiplicityOne : KPProductMultiplicityOneStatement.{u} :=
  kpProductMultiplicityOne_of_inputs kpJacquetInductionSupportCriterion
    kpInductionSocleCosocleOfJacquetMultiplicityOne

end Langlands.KazhdanPatterson
