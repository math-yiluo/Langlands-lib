import Langlands.Group.GL.BlockIwahoriDefinitions
import Langlands.Group.GL.ReindexCongr
import Langlands.Representation.CuspidalSupport.MinimalConjugatingCosetsProof
import Langlands.Representation.Shahidi.Geometry
import Langlands.Representation.Shahidi.IntertwiningCovariance

/-! # The normalizer of the ordinary Levi with two equal blocks -/

namespace Langlands.Shahidi

open GeneralLinear Geometric

universe u

variable {F : Type u} [Field F] {r : ℕ} (h : 0 < r)

local notation "B" => twoBlocks r r h h
local notation "G" => Langlands.GeneralLinear (r + r) F
local notation "w" => blockWeyl r r F

/-- In equal ranks the Weyl representative exchanges the two components of the Levi. -/
theorem blockWeyl_conjugate_twoBlockLevi (x : (B).Levi F) :
    w * (B).leviEmbedding F x * w⁻¹ = (B).leviEmbedding F (twoBlockLeviSwap h h F x) := by
  have hw := blockWeyl_conjugate_blockSum r r F (x 0) (x 1)
  rw [swapRank, RankinSelberg.reindex_finCongr_self] at hw
  rw [twoBlocks_leviEmbedding h h F x, twoBlocks_leviEmbedding h h F (twoBlockLeviSwap h h F x)]
  exact hw

/-- The inverse representative induces the same exchange on the common Levi. -/
theorem blockWeyl_inv_conjugate_twoBlockLevi (x : (B).Levi F) :
    w⁻¹ * (B).leviEmbedding F x * w = (B).leviEmbedding F (twoBlockLeviSwap h h F x) := by
  have hswap : twoBlockLeviSwap h h F (twoBlockLeviSwap h h F x) = x := by
    funext i
    fin_cases i <;> rfl
  have hw := blockWeyl_conjugate_twoBlockLevi h (twoBlockLeviSwap h h F x)
  rw [hswap] at hw
  simpa [mul_assoc] using (congrArg (fun z : G => w⁻¹ * z * w) hw).symm

private theorem mem_levi_of_commute_distinct_blockScalar {a : Fin 2 → Fˣ} (ha : a 0 ≠ a 1)
    {g : G} (hg : Commute ((B).blockScalar F a) g) : g ∈ (B).leviSubgroup F := by
  apply (CuspidalSupport.levi_mem_iff B g).mpr
  intro i j hij
  obtain ⟨⟨k, x⟩, rfl⟩ := (B).indexEquiv.surjective i
  obtain ⟨⟨l, y⟩, rfl⟩ := (B).indexEquiv.surjective j
  change blockIndex B ((B).index k x) ≠ blockIndex B ((B).index l y) at hij
  have hkl : k ≠ l := fun he =>
    hij ((blockIndex_index B k x).trans (he.trans (blockIndex_index B l y).symm))
  have hinj : Function.Injective a := by
    intro p q hpq
    fin_cases p <;> fin_cases q
    · rfl
    · exact (ha hpq).elim
    · exact (ha hpq.symm).elim
    · rfl
  have he := congrArg (fun z : G => z ((B).index k x) ((B).index l y)) hg.eq
  rw [(B).blockScalar_mul_apply, (B).mul_blockScalar_apply, mul_comm _ (a l : F)] at he
  have hz : ((a k : F) - (a l : F)) * g ((B).index k x) ((B).index l y) = 0 := by
    rw [sub_mul, sub_eq_zero, he]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Units.val_injective.ne (hinj.ne hkl)))

set_option maxHeartbeats 600000 in
/-- An element outside the ordinary Levi conjugating it into itself is the product of a Levi
element and the inverse of the Weyl representative that exchanges the two blocks. -/
theorem mul_blockWeyl_mem_levi_of_conj_le (t : Fˣ) (ht : t ≠ 1) (g : G)
    (hg : ∀ x ∈ (B).leviSubgroup F, g * x * g⁻¹ ∈ (B).leviSubgroup F)
    (hg₀ : g ∉ (B).leviSubgroup F) :
    g * w ∈ (B).leviSubgroup F := by
  classical
  let a : Fin 2 → Fˣ := ![t, 1]
  let d := (B).blockScalar F a
  let z := g⁻¹ * d * g
  have hz (x : G) (hx : x ∈ (B).leviSubgroup F) : Commute z x := by
    obtain ⟨m, hm⟩ := hg x hx
    have hd := congrArg ((B).leviEmbedding F) ((B).blockScalarLevi_commute F a m)
    simp only [map_mul] at hd
    change d * (B).leviEmbedding F m = (B).leviEmbedding F m * d at hd
    rw [hm] at hd
    change z * x = x * z
    simpa [z, mul_assoc] using congrArg (fun y : G => g⁻¹ * y * g) hd
  have hzL : z ∈ (B).leviSubgroup F :=
    mem_levi_of_commute_distinct_blockScalar h ht (hz d ((B).blockScalar_mem_leviSubgroup F a)).symm
  let zL := ((B).leviEquiv F).symm ⟨z, hzL⟩
  have hzC : zL ∈ Subgroup.center ((B).Levi F) := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply ((B).leviEquiv F).injective
    simp only [map_mul, zL, MulEquiv.apply_symm_apply]
    exact Subtype.ext (hz ((B).leviEmbedding F x) ⟨x, rfl⟩).eq.symm
  rw [Subgroup.center_pi] at hzC
  have hscalar (i : Fin 2) : ∃ t : Fˣ, GeneralLinear.scalar t = zL i := by
    have hi : zL i ∈ Subgroup.center (Langlands.GeneralLinear ((B).size i) F) :=
      hzC i (Set.mem_univ i)
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hi
    exact hi
  choose b hb using hscalar
  have hzb : (B).blockScalar F b = z := by
    change (B).leviEmbedding F ((B).blockScalarLevi F b) = z
    rw [show (B).blockScalarLevi F b = zL from funext hb]
    exact congrArg Subtype.val (((B).leviEquiv F).apply_symm_apply ⟨z, hzL⟩)
  have hmul : d * g = g * (B).blockScalar F b := by simp [hzb, z, mul_assoc]
  have hentry (i j : Fin 2) (x : Fin ((B).size i)) (y : Fin ((B).size j))
      (hne : g ((B).index i x) ((B).index j y) ≠ 0) : a i = b j := by
    have he := congrArg (fun u : G => u ((B).index i x) ((B).index j y)) hmul
    change ((B).blockScalar F a * g) ((B).index i x) ((B).index j y) = _ at he
    rw [(B).blockScalar_mul_apply, (B).mul_blockScalar_apply, mul_comm _ (b j : F)] at he
    exact Units.ext (mul_right_cancel₀ hne he)
  have hcol (k : Fin (r + r)) : ∃ l, g l k ≠ 0 := by
    by_contra! hzero
    have he := congrArg (fun u : G => u k k) (inv_mul_cancel g)
    change ((g⁻¹).val * g.val) k k = (1 : Matrix (Fin (r + r)) (Fin (r + r)) F) k k at he
    simp [Matrix.mul_apply, hzero] at he
  have hrow (k : Fin (r + r)) : ∃ l, g k l ≠ 0 := by
    by_contra! hzero
    have he := congrArg (fun u : G => u k k) (mul_inv_cancel g)
    change (g.val * (g⁻¹).val) k k = (1 : Matrix (Fin (r + r)) (Fin (r + r)) F) k k at he
    simp [Matrix.mul_apply, hzero] at he
  have hbval (j : Fin 2) : b j = t ∨ b j = 1 := by
    let y : Fin ((B).size j) := ⟨0, (B).positive j⟩
    obtain ⟨l, hl⟩ := hcol ((B).index j y)
    obtain ⟨⟨i, x⟩, rfl⟩ := (B).indexEquiv.surjective l
    have he := (hentry i j x y hl).symm
    fin_cases i
    · exact Or.inl he
    · exact Or.inr he
  have hbne : b 0 ≠ b 1 := by
    intro hbb
    have he (i : Fin 2) : a i = b 0 := by
      let x : Fin ((B).size i) := ⟨0, (B).positive i⟩
      obtain ⟨l, hl⟩ := hrow ((B).index i x)
      obtain ⟨⟨j, y⟩, rfl⟩ := (B).indexEquiv.surjective l
      have he := hentry i j x y hl
      fin_cases j
      · exact he
      · exact he.trans hbb.symm
    exact ht ((he 0).trans (he 1).symm)
  rcases hbval 0 with hb₀ | hb₀
  · have hb₁ := (hbval 1).resolve_left fun hb₁ => hbne (hb₀.trans hb₁.symm)
    have hba : b = a := by
      funext i
      fin_cases i
      · exact hb₀
      · exact hb₁
    have hcomm : Commute d g := by
      change d * g = g * d
      simpa [hba, d] using hmul
    exact (hg₀ (mem_levi_of_commute_distinct_blockScalar h (a := a) ht hcomm)).elim
  · have hb₁ := (hbval 1).resolve_right fun hb₁ => hbne (hb₀.trans hb₁.symm)
    have hw : w * d * w⁻¹ = (B).blockScalar F b := by
      rw [show d = (B).leviEmbedding F ((B).blockScalarLevi F a) from rfl,
        blockWeyl_conjugate_twoBlockLevi h]
      apply congrArg ((B).leviEmbedding F)
      funext i
      fin_cases i
      · exact congrArg GeneralLinear.scalar hb₀.symm
      · exact congrArg GeneralLinear.scalar hb₁.symm
    rw [← hw] at hmul
    apply mem_levi_of_commute_distinct_blockScalar h (a := a) ht
    change d * (g * w) = (g * w) * d
    simpa [mul_assoc] using congrArg (· * w) hmul

end Langlands.Shahidi
