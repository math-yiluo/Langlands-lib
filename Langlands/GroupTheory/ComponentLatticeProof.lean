import Langlands.GroupTheory.ComponentLattice
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Construction and refinement of stable component lattices -/

namespace Langlands.GroupTheory

universe u v w

variable {P B : Type*} [CommGroup P] [CommGroup B]

private theorem fg_of_embedding [hB : Group.FG B] (f : P →* B) (hf : Function.Injective f) :
    Group.FG P := by
  have : Module.Finite ℤ (Additive B) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp hB)
  exact GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp
    (Module.Finite.of_injective (MonoidHom.toAdditive f).toIntLinearMap hf))

private theorem finiteIndex_of_powers [Group.FG P] (H : Subgroup P)
    (h : ∀ x : P, ∃ n : ℕ, 0 < n ∧ x ^ n ∈ H) : H.FiniteIndex := by
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply CommGroup.finite_of_fg_isMulTorsion
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H y
  obtain ⟨n, hn, hx⟩ := h x
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr hx

private theorem torsion_bound (V : Subgroup P) [Group.FG V] :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ V, IsOfFinOrder x → x ^ n = 1 := by
  let T := CommGroup.torsion V
  have : Group.FG T := fg_of_embedding T.subtype T.subtype_injective
  have : Finite T := CommGroup.finite_of_fg_isMulTorsion T fun t =>
    T.subtype_injective.isOfFinOrder_iff.mp t.property
  refine ⟨Nat.card T, Nat.card_pos, fun x hx ht => ?_⟩
  let v : V := ⟨x, hx⟩
  let t : T := ⟨v, V.subtype_injective.isOfFinOrder_iff.mp ht⟩
  exact congrArg (V.subtype.comp T.subtype) (pow_card_eq_one' (x := t))

private theorem fg_lifts [Group.FG B] (c : P →* B) (hc : Function.Surjective c) :
    ∃ U : Subgroup P, U.FG ∧ ∀ b : B, ∃ x ∈ U, c x = b := by
  obtain ⟨S, hS, hgen⟩ := Group.exists_finite_of_isMulFG B
  obtain ⟨s, hs⟩ := hc.hasRightInverse
  let U := Subgroup.closure (s '' S)
  have hU : U.map c = ⊤ := by
    unfold U
    rw [MonoidHom.map_closure, Set.image_image, show (fun b => c (s b)) = id from funext hs,
      Set.image_id, hgen]
  exact ⟨U, (Subgroup.fg_iff U).mpr ⟨_, rfl, hS.image s⟩,
    fun b => Subgroup.mem_map.mp (hU.symm ▸ Subgroup.mem_top b)⟩

private theorem exists_componentLattice [Group.FG B] (σ : P ≃* P) (σB : B ≃* B) (c : P →* B)
    (hc : Function.Surjective c) (heq : ∀ x, c (σ x) = σB (c x))
    (hker : ∀ x, c x = 1 → IsOfFinOrder x) :
    ∃ L : Subgroup P, IsComponentLattice c σ L := by
  obtain ⟨U, hU, hlift⟩ := fg_lifts c hc
  let V := U ⊔ U.map σ.toMonoidHom
  have : Group.FG V := hU.sup (by infer_instance)
  obtain ⟨n, hn, hkill⟩ := torsion_bound V
  -- Compare a translate of a lift with any lift of the translated element.
  have compare (x y : P) (hx : x ∈ U) (hy : y ∈ U) (h : c (σ x) = c y) :
      σ (x ^ n) = y ^ n := by
    have hx' : σ x ∈ V := Subgroup.mem_sup_right (show σ x ∈ U.map σ.toMonoidHom from
      ⟨x, hx, rfl⟩)
    have hy' : y ∈ V := Subgroup.mem_sup_left hy
    rw [map_pow, ← div_eq_one, ← div_pow]
    exact hkill _ (V.div_mem hx' hy') (hker _ (by rw [map_div, h, div_self']))
  let L := U.map (powMonoidHom n)
  refine ⟨L, ?_, ?_, ?_⟩
  · apply IsMulTorsionFree.of_not_isOfFinOrder
    intro z hne ht
    apply hne
    apply Subtype.ext
    have ht' : IsOfFinOrder (z : P) := L.subtype.isOfFinOrder ht
    obtain ⟨x, hx, hxz⟩ := z.property
    change x ^ n = (z : P) at hxz
    rw [← hxz] at ht' ⊢
    exact hkill x (Subgroup.mem_sup_left hx) ((isOfFinOrder_pow.mp ht').resolve_right hn.ne')
  · apply le_antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨y, hy, he⟩ := hlift (c (σ x))
      exact ⟨y, hy, (compare x y hx hy he.symm).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, he⟩ := hlift (σB.symm (c y))
      exact ⟨x ^ n, ⟨x, hx, rfl⟩, compare x y hx hy (by rw [heq, he, σB.apply_symm_apply])⟩
  · apply finiteIndex_of_powers
    intro b
    obtain ⟨x, hx, rfl⟩ := hlift b
    exact ⟨n, hn, x ^ n, ⟨x, hx, rfl⟩, map_pow c x n⟩

/-- Finite index in the component group and elementwise torsion in the kernel
suffice to find a power of any element in the subgroup. -/
private theorem pow_mem_of_image_finiteIndex (c : P →* B)
    (hker : ∀ x, c x = 1 → IsOfFinOrder x) (K : Subgroup P) (hK : (K.map c).FiniteIndex)
    (x : P) : ∃ n : ℕ, 0 < n ∧ x ^ n ∈ K := by
  let m := (K.map c).index
  obtain ⟨y, hy, he⟩ := (K.map c).pow_index_mem (c x)
  have ht : IsOfFinOrder (x ^ m / y) := hker _ (by rw [map_div, map_pow, he, div_self'])
  obtain ⟨n, hn, heq⟩ := ht.exists_pow_eq_one
  rw [div_pow, div_eq_one] at heq
  refine ⟨m * n, Nat.mul_pos (Nat.pos_of_ne_zero hK.index_ne_zero) hn, ?_⟩
  rw [pow_mul, heq]
  exact K.pow_mem hy n

/-- Intersect a lattice with any stable subgroup whose quotient is torsion. -/
private theorem inf_of_powers [Group.FG B] {c : P →* B} {σ : P ≃* P}
    {L : Subgroup P} [Group.FG L] (hL : IsComponentLattice c σ L)
    (K : Subgroup P) (hσ : K.map σ.toMonoidHom = K)
    (hK : ∀ x : P, ∃ n : ℕ, 0 < n ∧ x ^ n ∈ K) :
    IsComponentLattice c σ (L ⊓ K) ∧ ((L ⊓ K).subgroupOf L).FiniteIndex := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have : IsMulTorsionFree L := hL.1
    exact (Subgroup.inclusion_injective inf_le_left).isMulTorsionFree _
  · rw [Subgroup.map_inf _ _ _ σ.injective, hL.2.1, hσ]
  · apply finiteIndex_of_powers
    intro b
    obtain ⟨x, hx, he⟩ := (L.map c).pow_index_mem b
    obtain ⟨n, hn, hxn⟩ := hK x
    refine ⟨(L.map c).index * n, Nat.mul_pos (Nat.pos_of_ne_zero hL.2.2.index_ne_zero) hn,
      x ^ n, ⟨L.pow_mem hx n, hxn⟩, ?_⟩
    rw [map_pow, he, pow_mul]
  · apply finiteIndex_of_powers
    intro x
    obtain ⟨n, hn, hx⟩ := hK x
    exact ⟨n, hn, Subgroup.mem_subgroupOf.mpr ⟨(x ^ n).property, hx⟩⟩

/-- Stable component lattices exist, project injectively and admit common
refinements and refinements in invariant finite-order character kernels. -/
theorem componentLattice : ComponentLatticeStatement.{u, v, w} := by
  intro P _ B _ _ σ σB c hc heq hker
  refine ⟨exists_componentLattice σ σB c hc heq hker, ?_⟩
  intro L hL
  have hinj : Function.Injective (c.comp L.subtype) := by
    have : IsMulTorsionFree L := hL.1
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    exact (L.subtype_injective.isOfFinOrder_iff.mp (hker x hx)).eq_one'
  have hfg := fg_of_embedding _ hinj
  refine ⟨hfg, hinj, ?_, ?_⟩
  · intro K hK
    exact inf_of_powers hL K hK.2.1 (pow_mem_of_image_finiteIndex c hker K hK.2.2)
  · intro D _ χ hχ hσ
    apply inf_of_powers hL χ.ker
    · ext x
      rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, MonoidHom.mem_ker,
        ← hσ (σ.symm x), σ.apply_symm_apply]
    · intro x
      obtain ⟨n, hn, he⟩ := hχ.exists_pow_eq_one
      refine ⟨n, hn, MonoidHom.mem_ker.mpr ?_⟩
      rw [map_pow, ← MonoidHom.pow_apply, he, MonoidHom.one_apply]

end Langlands.GroupTheory
