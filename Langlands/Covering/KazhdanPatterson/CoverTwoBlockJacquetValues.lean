import Langlands.Covering.KazhdanPatterson.CoverCartanLattice
import Langlands.Group.GL.UpperCorrectionHaar
import Langlands.Representation.Classification.ParabolicConeSubgroupProof
import Langlands.Covering.KazhdanPatterson.CoveredLeviRealUnitarization
import Langlands.Representation.CuspidalSupport.TotalConjugatingCountProof

/-! # Conjugates of central fundamental elements into a two-block covered Levi

Let `G̃` be a central cover of `GL_{s+1}(F)` by the `n`-th roots of unity, and let `z_b` be the
central fundamental element of the simple root `b`: an element of the covered Levi
`M̃_{J}`, `J = univ.erase b`, central there, projecting to `diag(ϖ^n I_{b+1}, I_{s-b})`. If an
element `g` of `G̃` projecting to a permutation matrix conjugates `M̃_J` onto the two-block
covered Levi `M̃_I`, `I = univ.erase a`, then `g⁻¹ z_b g` is central in `M̃_I`, so its projection
is a diagonal matrix constant on the two blocks. If `ϖ^n ≠ 1`, counting the entries `ϖ^n` shows
that either `b = a` and the projection is `diag(ϖ^n I_{a+1}, I_{s-a})`, or `b + 1 = s - a` and the
projection is `diag(I_{a+1}, ϖ^n I_{s-a})`. Under the same condition, let `ρ` be a nonzero
representation of `M̃_I` with central character `ω` whose twist by the real block determinant
character `χ_α` (`x ↦ ∏ i, |det x_i| ^ α i`) has a unitary central character. The module computes
the norm `‖ω(g⁻¹ z_b g)‖` in the two cases. It does not determine the complex value
`ω(g⁻¹ z_b g)`, which may have a nontrivial unitary factor.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open GeneralLinear (permutation permutation_mul_entry permutation_inv_conj_diagonal)

attribute [local instance] trivialCoefficientAction

universe u

section Diagonal

variable {F : Type u} [Field F] {m : ℕ}

/-- A diagonal matrix commuting with the block Levi of a shape has equal entries at two
coordinates of the same block. -/
theorem diagonal_eq_of_commute_leviSubgroup (B : GeneralLinear.BlockShape m)
    (d : Fin m → Fˣ) (D : GeneralLinear m F)
    (hD : (D : Matrix (Fin m) (Fin m) F) = Matrix.diagonal fun k => (d k : F))
    (hcomm : ∀ x ∈ B.leviSubgroup F, D * x = x * D) {p p' : Fin m}
    (hpp' : Geometric.blockIndex B p = Geometric.blockIndex B p') : d p = d p' := by
  classical
  let τ := Equiv.swap p p'
  have hτ : ∀ k, Geometric.blockIndex B (τ k) = Geometric.blockIndex B k := by
    intro k
    simp only [τ, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hpp']
    · rw [h2, hpp']
    · rfl
  have hmem : permutation m F τ ∈ B.leviSubgroup F := by
    rw [mem_leviSubgroup_iff_blockIndex]
    intro i j hij
    have h := permutation_mul_entry m F τ (1 : GeneralLinear m F) i j
    rw [mul_one] at h
    rw [h]
    change (1 : Matrix (Fin m) (Fin m) F) (τ⁻¹ i) j = 0
    rw [Matrix.one_apply_ne]
    intro hj
    apply hij
    rw [← hj, ← hτ (τ⁻¹ i), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hconj := permutation_inv_conj_diagonal F τ hD
  have hfix : (permutation m F τ)⁻¹ * D * permutation m F τ = D := by
    rw [mul_assoc, hcomm _ hmem, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [hfix, hD] at hconj
  have h := congrFun (congrFun hconj p) p
  simp only [Matrix.diagonal_apply_eq] at h
  have : τ p = p' := Equiv.swap_apply_left p p'
  rw [this] at h
  exact Units.ext h

end Diagonal

/-- The coordinates of `Fin (s + 1)` up to `a` are `a + 1` in number. -/
theorem card_filter_val_le {s : ℕ} (a : Fin s) :
    (Finset.univ.filter fun k : Fin (s + 1) => k.val ≤ a.val).card = a.val + 1 := by
  have h := Fin.card_filter_val_lt (n := s + 1) (m := a.val + 1)
  have he : (Finset.univ.filter fun k : Fin (s + 1) => k.val ≤ a.val) =
      Finset.univ.filter fun k : Fin (s + 1) => (k : ℕ) < a.val + 1 := by
    ext k
    simp
  rw [he, h]
  omega

/-- The blocks of the shape of `a` have sizes `a + 1` and `s - a`. -/
theorem size_maximalShape {s : ℕ} (a : Fin s) (i : Fin (maximalShape a).length) :
    (maximalShape a).size i = if i.val = 0 then a.val + 1 else s - a.val := by
  classical
  rw [← CuspidalSupport.TotalConjugatingCount.card_blockIndex_fiber, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have hlen := maximalShape_length a
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0, ← card_filter_val_le a]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Fin.val_inj, blockIndex_maximalShape, h0]
    split_ifs with hp <;> simp [hp]
  · rw [ite_eq_right h0]
    have hcomp : (Finset.univ.filter fun k : Fin (s + 1) => ¬ k.val ≤ a.val).card = s - a.val := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
        card_filter_val_le a, Finset.card_univ, Fintype.card_fin]
      omega
    rw [← hcomp]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Fin.val_inj, blockIndex_maximalShape]
    split_ifs with hp <;> omega

section Conjugate

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)) (ϖ : Fˣ)

/-- The diagonal entries of the central fundamental element of `b`: `ϖ^n` on the first block of
the shape of `b`, `1` on the second. -/
def fundamentalDiagonal (b : Fin s) (k : Fin (s + 1)) : Fˣ :=
  if k.val ≤ b.val then ϖ ^ n else 1

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The projection of `z_b` is the diagonal matrix with entries `fundamentalDiagonal ϖ b`. -/
theorem coe_projection_kpFundamentalCentral (b : Fin s) :
    ((projection σ (kpFundamentalCentral σ ϖ b) : GeneralLinear (s + 1) F) :
        Matrix (Fin (s + 1)) (Fin (s + 1)) F) =
      Matrix.diagonal fun k => (fundamentalDiagonal (n := n) ϖ b k : F) := by
  rw [projection_kpFundamentalCentral, GeneralLinear.BlockShape.coe_blockScalar]
  congr 1
  funext k
  have h := blockIndex_maximalShape b k
  change (Geometric.blockIndex (maximalShape b) k).val = _ at h
  have hlen := maximalShape_length b
  unfold fundamentalDiagonal
  change ((ϖ ^ (((maximalShape b).length - 1 -
      (Geometric.blockIndex (maximalShape b) k).val) * n) : Fˣ) : F) = _
  rw [h, hlen]
  split_ifs <;> simp

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- If `g` conjugates `M̃_J`, `J = univ.erase b`, onto `M̃_I`, `I = univ.erase a`, then
`g⁻¹ z_b g` commutes with `M̃_I`. -/
theorem conj_kpFundamentalCentral_commute (a b : Fin s) {g : σ.Extension}
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ (Finset.univ.erase b) ↔
      g⁻¹ * x * g ∈ kpStandardLevi σ (Finset.univ.erase a))
    {m : σ.Extension} (hm : m ∈ kpStandardLevi σ (Finset.univ.erase a)) :
    g⁻¹ * kpFundamentalCentral σ ϖ b * g * m = m * (g⁻¹ * kpFundamentalCentral σ ϖ b * g) := by
  have hm' : g * m * g⁻¹ ∈ kpStandardLevi σ (Finset.univ.erase b) := by
    apply (hg _).mpr
    have : g⁻¹ * (g * m * g⁻¹) * g = m := by group
    rw [this]
    exact hm
  have hc := kpFundamentalCentral_commute_of_mem σ ϖ b hm'
  calc g⁻¹ * kpFundamentalCentral σ ϖ b * g * m
      = g⁻¹ * (kpFundamentalCentral σ ϖ b * (g * m * g⁻¹)) * g := by group
    _ = g⁻¹ * ((g * m * g⁻¹) * kpFundamentalCentral σ ϖ b) * g := by rw [hc]
    _ = m * (g⁻¹ * kpFundamentalCentral σ ϖ b * g) := by group

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The projection of `g⁻¹ z_b g` for `g` projecting to the permutation matrix of `w` is the
diagonal matrix with entries `fundamentalDiagonal ϖ b (w k)`. -/
theorem coe_projection_conj_kpFundamentalCentral (b : Fin s) {g : σ.Extension}
    {w : Equiv.Perm (Fin (s + 1))} (hw : projection σ g = permutation (s + 1) F w) :
    ((projection σ (g⁻¹ * kpFundamentalCentral σ ϖ b * g) : GeneralLinear (s + 1) F) :
        Matrix (Fin (s + 1)) (Fin (s + 1)) F) =
      Matrix.diagonal fun k => (fundamentalDiagonal (n := n) ϖ b (w k) : F) := by
  rw [map_mul, map_mul, map_inv, hw]
  exact permutation_inv_conj_diagonal F w (coe_projection_kpFundamentalCentral σ ϖ b)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- **The two possible conjugates.** Let `g` project to the permutation matrix of `w` and
conjugate `M̃_J`, `J = univ.erase b`, onto `M̃_I`, `I = univ.erase a`, and let `ϖ^n ≠ 1`.
Either `b = a` and the diagonal of `g⁻¹ z_b g` is that of `z_a`, or `b + 1 = s - a` and the
diagonal is `1` on the first block of `I` and `ϖ^n` on the second. -/
theorem fundamentalDiagonal_conj_cases (hϖ : ϖ ^ n ≠ 1) (a b : Fin s) {g : σ.Extension}
    {w : Equiv.Perm (Fin (s + 1))} (hw : projection σ g = permutation (s + 1) F w)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ (Finset.univ.erase b) ↔
      g⁻¹ * x * g ∈ kpStandardLevi σ (Finset.univ.erase a)) :
    (b = a ∧ ∀ k, fundamentalDiagonal (n := n) ϖ b (w k) = fundamentalDiagonal (n := n) ϖ a k) ∨
      (b.val + 1 = s - a.val ∧ ∀ k, fundamentalDiagonal (n := n) ϖ b (w k) =
        if k.val ≤ a.val then 1 else ϖ ^ n) := by
  classical
  set f : Fin (s + 1) → Fˣ := fun k => fundamentalDiagonal (n := n) ϖ b (w k) with hf
  let P : Fin (s + 1) → Prop := fun k => (w k).val ≤ b.val
  have hfP : ∀ k, f k = if P k then ϖ ^ n else 1 := fun k => rfl
  -- `f` is constant on the blocks of `I`.
  have hconst : ∀ p p' : Fin (s + 1), (p.val ≤ a.val ↔ p'.val ≤ a.val) → f p = f p' := by
    intro p p' hpp'
    apply diagonal_eq_of_commute_leviSubgroup (maximalShape a) f
      (projection σ (g⁻¹ * kpFundamentalCentral σ ϖ b * g))
      (coe_projection_conj_kpFundamentalCentral σ ϖ b hw)
    · intro X hX
      obtain ⟨x, rfl⟩ := projection_surjective σ X
      have hx : x ∈ kpStandardLevi σ (Finset.univ.erase a) := (mem_kpStandardLevi σ _ x).mpr hX
      rw [← map_mul, ← map_mul, conj_kpFundamentalCentral_commute σ ϖ a b hg hx]
    · apply Fin.ext
      rw [blockIndex_maximalShape, blockIndex_maximalShape]
      by_cases hp : p.val ≤ a.val
      · rw [ite_eq_left hp, ite_eq_left (hpp'.mp hp)]
      · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hpp'.mpr h))]
  have hPf : ∀ k, P k ↔ f k = ϖ ^ n := by
    intro k
    rw [hfP]
    split_ifs with h
    · exact iff_of_true h rfl
    · exact iff_of_false h (fun h' => hϖ h'.symm)
  have hPconst : ∀ p p' : Fin (s + 1), (p.val ≤ a.val ↔ p'.val ≤ a.val) → (P p ↔ P p') := by
    intro p p' h
    rw [hPf, hPf, hconst p p' h]
  -- Counting the coordinates where `f` is `ϖ^n`.
  have hcount : (Finset.univ.filter P).card = b.val + 1 := by
    rw [← card_filter_val_le b]
    refine Finset.card_nbij' w w.symm ?_ ?_ ?_ ?_
    · intro k hk
      simpa [P] using hk
    · intro k hk
      simpa [P] using hk
    · intro k _
      simp
    · intro k _
      simp
  let k₀ : Fin (s + 1) := 0
  let k₁ : Fin (s + 1) := Fin.last s
  have hk₀ : k₀.val ≤ a.val := Nat.zero_le _
  have hk₁ : ¬ k₁.val ≤ a.val := by
    simp only [k₁, Fin.val_last]
    omega
  have hlow : ∀ k : Fin (s + 1), k.val ≤ a.val → (P k ↔ P k₀) := fun k hk =>
    hPconst k k₀ (iff_of_true hk hk₀)
  have hhigh : ∀ k : Fin (s + 1), ¬ k.val ≤ a.val → (P k ↔ P k₁) := fun k hk =>
    hPconst k k₁ (iff_of_false hk hk₁)
  have hcomp : (Finset.univ.filter fun k : Fin (s + 1) => ¬ k.val ≤ a.val).card = s - a.val := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      card_filter_val_le a, Finset.card_univ, Fintype.card_fin]
    omega
  have hb := b.isLt
  have ha := a.isLt
  by_cases h₀ : P k₀ <;> by_cases h₁ : P k₁
  · -- `P` holds everywhere: too many coordinates.
    exfalso
    have : Finset.univ.filter P = Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hk : k.val ≤ a.val
      · exact (hlow k hk).mpr h₀
      · exact (hhigh k hk).mpr h₁
    rw [this, Finset.card_univ, Fintype.card_fin] at hcount
    omega
  · -- `P` holds exactly on the first block.
    left
    have hS : Finset.univ.filter P = Finset.univ.filter fun k : Fin (s + 1) => k.val ≤ a.val := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hk : k.val ≤ a.val
      · exact iff_of_true ((hlow k hk).mpr h₀) hk
      · exact iff_of_false (fun h => h₁ ((hhigh k hk).mp h)) hk
    rw [hS, card_filter_val_le a] at hcount
    have hba : b = a := Fin.ext (by omega)
    refine ⟨hba, fun k => ?_⟩
    change f k = _
    rw [hfP]
    unfold fundamentalDiagonal
    by_cases hk : k.val ≤ a.val
    · rw [ite_eq_left ((hlow k hk).mpr h₀), ite_eq_left hk]
    · rw [ite_eq_right (fun h => h₁ ((hhigh k hk).mp h)), ite_eq_right hk]
  · -- `P` holds exactly on the second block.
    right
    have hS : Finset.univ.filter P =
        Finset.univ.filter fun k : Fin (s + 1) => ¬ k.val ≤ a.val := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hk : k.val ≤ a.val
      · exact iff_of_false (fun h => h₀ ((hlow k hk).mp h)) (not_not.mpr hk)
      · exact iff_of_true ((hhigh k hk).mpr h₁) hk
    rw [hS, hcomp] at hcount
    refine ⟨hcount.symm, fun k => ?_⟩
    change f k = _
    rw [hfP]
    by_cases hk : k.val ≤ a.val
    · rw [ite_eq_right (fun h => h₀ ((hlow k hk).mp h)), ite_eq_left hk]
    · rw [ite_eq_left ((hhigh k hk).mpr h₁), ite_eq_right hk]
  · -- `P` holds nowhere: too few coordinates.
    exfalso
    have : Finset.univ.filter P = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      by_cases hk : k.val ≤ a.val
      · exact fun h => h₀ ((hlow k hk).mp h)
      · exact fun h => h₁ ((hhigh k hk).mp h)
    rw [this, Finset.card_empty] at hcount
    omega

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Two elements `g, g'` projecting to permutation matrices of `w, w'` give the same diagonal
`D` to the conjugate of `z_b`. If `D` separates the two blocks of `I = univ.erase a`, then
`g⁻¹ g'` lies in `M̃_I`. -/
theorem inv_mul_mem_kpStandardLevi_of_fundamentalDiagonal (a b : Fin s)
    (Dg : Fin (s + 1) → Fˣ)
    (hD : ∀ p p' : Fin (s + 1), Dg p = Dg p' → (p.val ≤ a.val ↔ p'.val ≤ a.val))
    {g g' : σ.Extension} {w w' : Equiv.Perm (Fin (s + 1))}
    (hw : projection σ g = permutation (s + 1) F w)
    (hw' : projection σ g' = permutation (s + 1) F w')
    (h : ∀ k, fundamentalDiagonal (n := n) ϖ b (w k) = Dg k)
    (h' : ∀ k, fundamentalDiagonal (n := n) ϖ b (w' k) = Dg k) :
    g⁻¹ * g' ∈ kpStandardLevi σ (Finset.univ.erase a) := by
  rw [mem_kpStandardLevi, map_mul, map_inv, hw, hw', ← map_inv, ← map_mul,
    mem_leviSubgroup_iff_blockIndex]
  intro i j hij
  have he := permutation_mul_entry (s + 1) F (w⁻¹ * w') (1 : GeneralLinear (s + 1) F) i j
  rw [mul_one] at he
  rw [he]
  change (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) F) ((w⁻¹ * w')⁻¹ i) j = 0
  rw [Matrix.one_apply_ne]
  intro hj
  apply hij
  have hi : i = (w⁻¹ * w') j := by
    rw [← hj, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hDv : Dg i = Dg j := by
    rw [← h i, ← h' j, hi, ← Equiv.Perm.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul]
  have hij' := hD i j hDv
  apply Fin.ext
  rw [blockIndex_maximalShape, blockIndex_maximalShape]
  by_cases hp : i.val ≤ a.val
  · rw [ite_eq_left hp, ite_eq_left (hij'.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hij'.mpr h))]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The diagonal of `z_a` separates the two blocks of `univ.erase a` when `ϖ^n ≠ 1`. -/
theorem fundamentalDiagonal_separates (hϖ : ϖ ^ n ≠ 1) (a : Fin s) (p p' : Fin (s + 1))
    (h : fundamentalDiagonal (n := n) ϖ a p = fundamentalDiagonal (n := n) ϖ a p') :
    p.val ≤ a.val ↔ p'.val ≤ a.val := by
  unfold fundamentalDiagonal at h
  by_cases hp : p.val ≤ a.val <;> by_cases hp' : p'.val ≤ a.val <;>
    simp only [hp, hp', ite_true, ite_false] at h ⊢
  · exact (hϖ h).elim
  · exact (hϖ h.symm).elim

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The swapped diagonal separates the two blocks of `univ.erase a` when `ϖ^n ≠ 1`. -/
theorem swappedDiagonal_separates (hϖ : ϖ ^ n ≠ 1) (a : Fin s) (p p' : Fin (s + 1))
    (h : (if p.val ≤ a.val then (1 : Fˣ) else ϖ ^ n) =
      if p'.val ≤ a.val then (1 : Fˣ) else ϖ ^ n) :
    p.val ≤ a.val ↔ p'.val ≤ a.val := by
  by_cases hp : p.val ≤ a.val <;> by_cases hp' : p'.val ≤ a.val <;>
    simp only [hp, hp', ite_true, ite_false] at h ⊢
  · exact (hϖ h.symm).elim
  · exact (hϖ h).elim

end Conjugate

section Values

/-- If `ρ` has central character `ω` and the twist of `ρ` by `χ` has a unitary central character,
then `‖χ(z)‖ ‖ω(z)‖ = 1` for every central `z`, provided `ρ` is nonzero. -/
theorem norm_twist_mul_norm_centralCharacter {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (ω : Subgroup.center G →* ℂˣ)
    (hω : ∀ (z : Subgroup.center G) (v : V), ρ z v = (ω z : ℂ) • v) (χ : G →* ℂˣ)
    (c : UnitaryCentralCharacter (twist χ ρ)) {v : V} (hv : v ≠ 0) (z : Subgroup.center G) :
    ‖(χ (z : G) : ℂ)‖ * ‖(ω z : ℂ)‖ = 1 := by
  have h1 := c.acts z v
  change ((χ (z : G) : ℂˣ) : ℂ) • ρ z v = _ at h1
  rw [hω, smul_smul] at h1
  have h2 : ((χ (z : G) : ℂˣ) : ℂ) * (ω z : ℂ) = (c.character z : ℂ) := by
    by_contra hne
    apply hv
    have h3 := sub_eq_zero.mpr h1
    rw [← sub_smul] at h3
    exact (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne)
  rw [← norm_mul, h2, c.norm_eq_one]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

/-- The real block determinant twist of an element of a covered Levi whose projection is a block
scalar matrix with entries `c i`. -/
theorem coveredLeviBlockRealPowerCharacter_of_blockScalar (B : GeneralLinear.BlockShape r)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (α : Fin B.length → ℝ)
    (y : leviPreimage B σ) (c : Fin B.length → Fˣ)
    (hy : projection σ y.1 = B.blockScalar F c) :
    (coveredLeviBlockRealPowerCharacter B σ α y : ℂ) =
      ((∏ i : Fin B.length,
        (LocalField.residueNormalizedAbsoluteValue F (c i : F) ^ B.size i) ^ α i : ℝ) : ℂ) := by
  rw [coe_coveredLeviBlockRealPowerCharacter]
  have hblock : coveredLeviBlockProjection B σ y = B.blockScalarLevi F c := by
    apply B.leviEmbedding_injective F
    rw [leviEmbedding_coveredLeviBlockProjection, hy]
    rfl
  congr 2
  funext i
  have hdet : GeneralLinear.determinant
      (GeneralLinear.scalar (c i) : GeneralLinear (B.size i) F) = c i ^ B.size i := by
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  rw [hblock, GeneralLinear.BlockShape.blockScalarLevi_apply, hdet,
    Units.val_pow_eq_pow_val, map_pow]

/-- A block scalar matrix with a single entry `u`, at block `j`, has real block determinant twist
`(|u|^{size j})^{α j}`. -/
theorem coveredLeviBlockRealPowerCharacter_of_mulSingle (B : GeneralLinear.BlockShape r)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (α : Fin B.length → ℝ)
    (y : leviPreimage B σ) (j : Fin B.length) (u : Fˣ)
    (hy : projection σ y.1 = B.blockScalar F (Pi.mulSingle j u)) :
    (coveredLeviBlockRealPowerCharacter B σ α y : ℂ) =
      (((LocalField.residueNormalizedAbsoluteValue F (u : F) ^ B.size j) ^ α j : ℝ) : ℂ) := by
  rw [coveredLeviBlockRealPowerCharacter_of_blockScalar B σ α y _ hy]
  congr 1
  rw [Finset.prod_eq_single j]
  · rw [Pi.mulSingle_eq_same]
  · intro i _ hij
    rw [Pi.mulSingle_eq_of_ne hij, Units.val_one, map_one, one_pow, Real.one_rpow]
  · intro h
    exact absurd (Finset.mem_univ j) h

variable {s : ℕ}

/-- The first block of the shape of `a`. -/
def maximalShapeFirst (a : Fin s) : Fin (maximalShape a).length :=
  ⟨0, by rw [maximalShape_length]; norm_num⟩

/-- The second block of the shape of `a`. -/
def maximalShapeSecond (a : Fin s) : Fin (maximalShape a).length :=
  ⟨1, by rw [maximalShape_length]; norm_num⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The block scalar matrix of the shape of `a` with entry `u` on the first block and `1` on the
second is the diagonal matrix with entries `u` up to `a` and `1` after. -/
theorem coe_blockScalar_mulSingle_first (a : Fin s) (u : Fˣ) :
    ((maximalShape a).blockScalar F (Pi.mulSingle (maximalShapeFirst a) u) :
        Matrix (Fin (s + 1)) (Fin (s + 1)) F) =
      Matrix.diagonal fun k => ((if k.val ≤ a.val then u else 1 : Fˣ) : F) := by
  rw [GeneralLinear.BlockShape.coe_blockScalar]
  congr 1
  funext k
  have h := blockIndex_maximalShape a k
  change (((Pi.mulSingle (maximalShapeFirst a) u : Fin (maximalShape a).length → Fˣ)
    (Geometric.blockIndex (maximalShape a) k) : Fˣ) : F) = _
  by_cases hk : k.val ≤ a.val
  · have he : Geometric.blockIndex (maximalShape a) k = maximalShapeFirst a :=
      Fin.ext (by rw [h, ite_eq_left hk]; rfl)
    rw [he, Pi.mulSingle_eq_same, ite_eq_left hk]
  · have he : Geometric.blockIndex (maximalShape a) k ≠ maximalShapeFirst a := by
      intro he
      have := congrArg Fin.val he
      rw [h, ite_eq_right hk] at this
      exact absurd this (by simp [maximalShapeFirst])
    rw [Pi.mulSingle_eq_of_ne he, ite_eq_right hk]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The block scalar matrix of the shape of `a` with entry `1` on the first block and `u` on the
second is the diagonal matrix with entries `1` up to `a` and `u` after. -/
theorem coe_blockScalar_mulSingle_second (a : Fin s) (u : Fˣ) :
    ((maximalShape a).blockScalar F (Pi.mulSingle (maximalShapeSecond a) u) :
        Matrix (Fin (s + 1)) (Fin (s + 1)) F) =
      Matrix.diagonal fun k => ((if k.val ≤ a.val then 1 else u : Fˣ) : F) := by
  rw [GeneralLinear.BlockShape.coe_blockScalar]
  congr 1
  funext k
  have h := blockIndex_maximalShape a k
  change (((Pi.mulSingle (maximalShapeSecond a) u : Fin (maximalShape a).length → Fˣ)
    (Geometric.blockIndex (maximalShape a) k) : Fˣ) : F) = _
  by_cases hk : k.val ≤ a.val
  · have he : Geometric.blockIndex (maximalShape a) k ≠ maximalShapeSecond a := by
      intro he
      have := congrArg Fin.val he
      rw [h, ite_eq_left hk] at this
      exact absurd this (by simp [maximalShapeSecond])
    rw [Pi.mulSingle_eq_of_ne he, ite_eq_left hk]
  · have he : Geometric.blockIndex (maximalShape a) k = maximalShapeSecond a :=
      Fin.ext (by rw [h, ite_eq_right hk]; rfl)
    rw [he, Pi.mulSingle_eq_same, ite_eq_right hk]

end Values

section PieceValues

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)) (D : LocalSplitData (projection σ))
  (ϖ : Fˣ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `g⁻¹ z_b g` lies in `M̃_I` when `g` conjugates `M̃_J` onto `M̃_I`. -/
theorem conj_kpFundamentalCentral_mem (a b : Fin s) {g : σ.Extension}
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ (Finset.univ.erase b) ↔
      g⁻¹ * x * g ∈ kpStandardLevi σ (Finset.univ.erase a)) :
    g⁻¹ * kpFundamentalCentral σ ϖ b * g ∈ kpStandardLevi σ (Finset.univ.erase a) :=
  (hg _).mp (kpFundamentalCentral_mem σ ϖ b)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `g⁻¹ z_b g` is central in `M̃_I` when `g` conjugates `M̃_J` onto `M̃_I`. -/
theorem conj_kpFundamentalCentral_mem_center (a b : Fin s) {g : σ.Extension}
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ (Finset.univ.erase b) ↔
      g⁻¹ * x * g ∈ kpStandardLevi σ (Finset.univ.erase a)) :
    (⟨g⁻¹ * kpFundamentalCentral σ ϖ b * g, conj_kpFundamentalCentral_mem σ ϖ a b hg⟩ :
      kpStandardLevi σ (Finset.univ.erase a)) ∈
        Subgroup.center (kpStandardLevi σ (Finset.univ.erase a)) := by
  rw [Subgroup.mem_center_iff]
  intro m
  apply Subtype.ext
  exact (conj_kpFundamentalCentral_commute σ ϖ a b hg m.2).symm

/-- **Norms of the central-character values on the full pieces.** Let `ϖ^n ≠ 1`, and let `ρ` be
a nonzero representation of `M̃_I`, `I = univ.erase a`, with central character `ω`, and suppose
that the real block determinant twist of `ρ` by `α` has a unitary central character. Let `g`
project to a permutation matrix and conjugate `M̃_J`, `J = univ.erase b`, onto `M̃_I`. Then the
norm of `ω(g⁻¹ z_b g)` is the inverse of `(|ϖ^n|^{a+1})^{α₁}` with `b = a`, or the inverse of
`(|ϖ^n|^{s-a})^{α₂}` with `b + 1 = s - a`. -/
theorem norm_centralCharacter_conj_kpFundamentalCentral (hϖ : ϖ ^ n ≠ 1) (a b : Fin s)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (kpStandardLevi σ (Finset.univ.erase a)) V)
    (ω : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a)) →* ℂˣ)
    (hω : ∀ (z : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a))) (v : V),
      ρ (z : kpStandardLevi σ (Finset.univ.erase a)) v = (ω z : ℂ) • v)
    (α : Fin (maximalShape a).length → ℝ)
    (c : letI : TopologicalSpace σ.Extension := D.topology
      UnitaryCentralCharacter
        (twist (coveredLeviBlockRealPowerCharacter (maximalShape a) σ α) ρ))
    {v : V} (hv : v ≠ 0) {g : σ.Extension} {w : Equiv.Perm (Fin (s + 1))}
    (hw : projection σ g = permutation (s + 1) F w)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ (Finset.univ.erase b) ↔
      g⁻¹ * x * g ∈ kpStandardLevi σ (Finset.univ.erase a)) :
    let y : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a)) :=
      ⟨_, conj_kpFundamentalCentral_mem_center σ ϖ a b hg⟩
    (b = a ∧ (∀ k, fundamentalDiagonal (n := n) ϖ b (w k) = fundamentalDiagonal (n := n) ϖ a k) ∧
        ‖(ω y : ℂ)‖ * ((LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) ^
        (a.val + 1)) ^ α (maximalShapeFirst a)) = 1) ∨
      (b.val + 1 = s - a.val ∧ (∀ k, fundamentalDiagonal (n := n) ϖ b (w k) =
          if k.val ≤ a.val then 1 else ϖ ^ n) ∧ ‖(ω y : ℂ)‖ *
        ((LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) ^ (s - a.val)) ^
          α (maximalShapeSecond a)) = 1) := by
  intro y
  let _ : TopologicalSpace σ.Extension := D.topology
  let yL : leviPreimage (maximalShape a) σ := (y : kpStandardLevi σ (Finset.univ.erase a))
  have hnorm := norm_twist_mul_norm_centralCharacter ρ ω hω _ c hv y
  have hdiag := coe_projection_conj_kpFundamentalCentral σ ϖ b hw
  have hnn : ∀ x : ℝ, 0 ≤ x → ‖((x : ℝ) : ℂ)‖ = x := fun x hx => by
    rw [Complex.norm_real, Real.norm_of_nonneg hx]
  have hν : 0 ≤ LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) :=
    (LocalField.residueNormalizedAbsoluteValue F).nonneg _
  rcases fundamentalDiagonal_conj_cases σ ϖ hϖ a b hw hg with ⟨hba, hk⟩ | ⟨hba, hk⟩
  · left
    refine ⟨hba, hk, ?_⟩
    have hy : projection σ yL.1 =
        (maximalShape a).blockScalar F (Pi.mulSingle (maximalShapeFirst a) (ϖ ^ n)) := by
      apply Units.ext
      change ((projection σ (g⁻¹ * kpFundamentalCentral σ ϖ b * g) : GeneralLinear (s + 1) F) :
        Matrix (Fin (s + 1)) (Fin (s + 1)) F) = _
      rw [hdiag, coe_blockScalar_mulSingle_first]
      congr 1
      funext k
      rw [hk k]
      rfl
    have hχ := coveredLeviBlockRealPowerCharacter_of_mulSingle (maximalShape a) σ α yL _ _ hy
    have hs : (maximalShape a).size (maximalShapeFirst a) = a.val + 1 := by
      rw [size_maximalShape]
      simp [maximalShapeFirst]
    rw [hs] at hχ
    have hE : ‖((coveredLeviBlockRealPowerCharacter (maximalShape a) σ α yL : ℂˣ) : ℂ)‖ =
        (LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) ^ (a.val + 1)) ^
          α (maximalShapeFirst a) := by
      rw [hχ, hnn _ (Real.rpow_nonneg (pow_nonneg hν _) _)]
    calc ‖(ω y : ℂ)‖ * _ = ‖((coveredLeviBlockRealPowerCharacter (maximalShape a) σ α yL :
          ℂˣ) : ℂ)‖ * ‖(ω y : ℂ)‖ := by rw [hE, mul_comm]
      _ = 1 := hnorm
  · right
    refine ⟨hba, hk, ?_⟩
    have hy : projection σ yL.1 =
        (maximalShape a).blockScalar F (Pi.mulSingle (maximalShapeSecond a) (ϖ ^ n)) := by
      apply Units.ext
      change ((projection σ (g⁻¹ * kpFundamentalCentral σ ϖ b * g) : GeneralLinear (s + 1) F) :
        Matrix (Fin (s + 1)) (Fin (s + 1)) F) = _
      rw [hdiag, coe_blockScalar_mulSingle_second]
      congr 1
      funext k
      rw [hk k]
    have hχ := coveredLeviBlockRealPowerCharacter_of_mulSingle (maximalShape a) σ α yL _ _ hy
    have hs : (maximalShape a).size (maximalShapeSecond a) = s - a.val := by
      rw [size_maximalShape]
      simp [maximalShapeSecond]
    rw [hs] at hχ
    have hE : ‖((coveredLeviBlockRealPowerCharacter (maximalShape a) σ α yL : ℂˣ) : ℂ)‖ =
        (LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) ^ (s - a.val)) ^
          α (maximalShapeSecond a) := by
      rw [hχ, hnn _ (Real.rpow_nonneg (pow_nonneg hν _) _)]
    calc ‖(ω y : ℂ)‖ * _ = ‖((coveredLeviBlockRealPowerCharacter (maximalShape a) σ α yL :
          ℂˣ) : ℂ)‖ * ‖(ω y : ℂ)‖ := by rw [hE, mul_comm]
      _ = 1 := hnorm

end PieceValues

end Langlands.KazhdanPatterson
