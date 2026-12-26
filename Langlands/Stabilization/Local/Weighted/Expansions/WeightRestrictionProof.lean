import Langlands.Stabilization.Local.Weighted.Expansions.WeightRestriction

/-! # Restriction of the rank-one calculation and signed volumes -/

noncomputable section
open Classical Langlands.GMFamily

namespace Langlands.Stabilization.Local.Weighted.Expansions
namespace Weights

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q R : Finset E} {β : E}
  {G : Type*} [Group G] {M : Subgroup G} {U : E → Subgroup G}
  {K : Type*} [NontriviallyNormedField K]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace K V]

omit [InnerProductSpace ℝ E] in
private lemma filter_eq (sub : Q ⊆ R) (keep : ∀ n : ℤ, n • β ∈ R → n • β ∈ Q)
    (P : E → Prop) [DecidablePred P] (hP : ∀ γ, P γ → ∃ n : ℤ, γ = n • β) :
    Q.filter P = R.filter P := by
  ext γ
  simp only [Finset.mem_filter]
  refine ⟨fun h => ⟨sub h.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  obtain ⟨n, rfl⟩ := hP γ h.2
  exact keep n h.1

omit [InnerProductSpace ℝ E] in
private lemma same_groups (M : Subgroup G) (U : E → Subgroup G)
    (sub : Q ⊆ R) (keep : ∀ n : ℤ, n • β ∈ R → n • β ∈ Q) :
    multipleGroup M Q U β = multipleGroup M R U β ∧
    oppositeRootGroup Q U β = oppositeRootGroup R U β := by
  constructor
  · unfold multipleGroup
    rw [filter_eq sub keep (fun γ => ∃ n : ℤ, γ = n • β) (fun _ h => h)]
  · unfold oppositeRootGroup
    rw [filter_eq sub keep (fun γ => ∃ n : ℕ, 0 < n ∧ γ = -(n • β))]
    rintro _ ⟨n, _, rfl⟩
    exact ⟨-(n : ℤ), by simp⟩

private def leading (H : Subgroup G) (h : M ≤ H) (O : Subgroup G)
    (D : RankOneTest K H E V) (u : M) : E :=
  let m : M.subgroupOf H := ⟨⟨u.val, h u.property⟩, u.property⟩
  rhoArt (M.subgroupOf H) (O.subgroupOf H) D.cocharacter D.representation D.vector
    D.weight D.coroot m • D.coroot

private lemma transport {H H' O O' : Subgroup G} (h : M ≤ H) (h' : M ≤ H')
    (sameH : H' = H) (sameO : O' = O) (D : RankOneTest K H E V) :
    ∃ D' : RankOneTest K H' E V, ∀ u : M, leading H' h' O' D' u = leading H h O D u := by
  subst H' O'
  exact ⟨D, fun _ => rfl⟩

private lemma no_self (R : Finset E) (hb : β ≠ 0) : β ∉ higherMultiples R β := by
  intro h
  obtain ⟨_, n, hn, e⟩ := Finset.mem_filter.mp h
  have he : (n : ℝ) = 1 := smul_left_injective ℝ hb (by
    change (n : ℝ) • β = (1 : ℝ) • β
    rw [Nat.cast_smul_eq_nsmul, one_smul, ← e])
  exact hn.ne' (by exact_mod_cast he)

private lemma card_bound (h0 : 0 ∉ R) (hb : β ∈ R) :
    (higherMultiples R β).card < R.card := by
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
  exact no_self R (fun e => h0 (e ▸ hb)) (h hb)

private lemma card_step (h0 : 0 ∉ R) {γ : E} (hg : γ ∈ higherMultiples R β) :
    (higherMultiples R γ).card < (higherMultiples R β).card := by
  obtain ⟨hγ, n, hn, e⟩ := Finset.mem_filter.mp hg
  refine Finset.card_lt_card ⟨?_, fun h => no_self R (fun e => h0 (e ▸ hγ)) (h hg)⟩
  intro δ hd
  obtain ⟨hdR, m, hm, rfl⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hdR, m * n, one_lt_mul_of_lt_of_le hm hn.le,
    by rw [e, mul_smul]⟩

private lemma split_eq (h0 : 0 ∉ R) (sub : Q ⊆ R)
    (keep : ∀ β ∈ Q, ∀ n : ℤ, n • β ∈ R → n • β ∈ Q)
    {c' c : E → E} (hc : ∀ β ∈ Q, c' β = c β) (hb : β ∈ Q) :
    splitRho Q c' β = splitRho R c β := by
  have hh (γ : E) (hg : γ ∈ Q) : higherMultiples Q γ = higherMultiples R γ := by
    apply filter_eq sub (keep γ hg)
    rintro _ ⟨n, _, rfl⟩
    exact ⟨n, by simp⟩
  have aux (k m : ℕ) (γ : E) (hg : γ ∈ Q)
      (hk : (higherMultiples R γ).card < k) (hm : (higherMultiples R γ).card < m) :
      splitRhoAux Q c' k γ = splitRhoAux R c m γ := by
    induction k generalizing m γ with
    | zero => omega
    | succ k ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [splitRhoAux, ite_eq_left hg, splitRhoAux, ite_eq_left (sub hg), hc γ hg, hh γ hg]
        congr 1
        refine Finset.sum_congr rfl fun δ hd => ?_
        have hlt := card_step h0 hd
        rw [← hh γ hg] at hd
        exact ih m δ (Finset.mem_filter.mp hd).1 (by omega) (by omega)
  exact aux Q.card R.card β hb (by rw [← hh β hb]; exact card_bound (fun h => h0 (sub h)) hb)
    (card_bound h0 (sub hb))

private lemma weight_eq {I : Type} {J : Submodule ℤ (I → ℤ)}
    {c' c : (I → ℤ) → E} (hc : ∀ α ∈ J, c' α = c α)
    (χ : (I → ℤ) → Module.Dual ℝ E) {S B : Finset (I → ℤ)} {n : ℕ}
    (hb : B ∈ basesIn S n J) : basisWeight χ c' B = basisWeight χ c B := by
  have hJ : rootLattice B = J := (Finset.mem_filter.mp hb).2
  have h (α : I → ℤ) (ha : α ∈ B) := hc α (by rw [← hJ]; exact Submodule.subset_span ha)
  have e : (fun α : B => c' α.val) = (fun α : B => c α.val) := funext fun α => h _ α.property
  unfold basisWeight rootVolume
  rw [e]
  congr 1
  exact Finset.prod_congr rfl fun α ha => by rw [h α ha]

end Weights
open Weights

universe u v w z

/-- The lattice cut preserves the full rank-one calculation on the retained roots. -/
theorem weightRestriction : WeightRestrictionStatement.{u, v, w, z} := by
  intro E _ _ _ a R h0 I _ X J G _ M U K _ V _ _ tests
  let Q := R.filter fun β => restrictedRoot a β ∈ J.map X
  have sub : Q ⊆ R := Finset.filter_subset _ _
  have keep (β : E) (hb : β ∈ Q) (n : ℤ) (hn : n • β ∈ R) : n • β ∈ Q := by
    refine Finset.mem_filter.mpr ⟨hn, ?_⟩
    unfold restrictedRoot
    rw [map_zsmul]
    exact (J.map X).smul_mem n (Finset.mem_filter.mp hb).2
  have groups (β : E) (hb : β ∈ Q) := same_groups M U sub (keep β hb)
  refine ⟨groups, ?_⟩
  have move (β : Q) := transport (M := M) le_sup_left le_sup_left
    (groups β.val β.property).1 (groups β.val β.property).2 (tests ⟨β.val, sub β.property⟩)
  choose tests' hm using move
  refine ⟨tests', fun u => ?_⟩
  let c := rankOneLeading (V := fun β : R => V β.val) M R U tests u
  let c' := rankOneLeading (V := fun β : Q => V β.val) M Q U tests' u
  have hc (β : E) (hb : β ∈ Q) : c' β = c β := by
    unfold c' c rankOneLeading
    rw [dite_eq_left hb, dite_eq_left (sub hb)]
    exact hm ⟨β, hb⟩ u
  have proj (α : I → ℤ) (ha : α ∈ J) :
      projectedRho a Q (splitRho Q c') (X α) = projectedRho a R (splitRho R c) (X α) := by
    have e : Q.filter (fun β => restrictedRoot a β = X α) =
        R.filter (fun β => restrictedRoot a β = X α) := by
      ext β
      simp only [Q, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, α, ha, h.2.symm⟩, h.2⟩⟩
    unfold projectedRho
    refine Finset.sum_congr e fun β hb => ?_
    rw [← e] at hb
    rw [split_eq h0 sub keep hc (Finset.mem_filter.mp hb).1]
  refine ⟨proj, fun S n B hB => ?_⟩
  exact weight_eq (c' := fun α => projectedRho a Q (splitRho Q c') (X α))
    (c := fun α => projectedRho a R (splitRho R c) (X α)) proj (fun α => innerₗ a (X α)) hB

end Langlands.Stabilization.Local.Weighted.Expansions
