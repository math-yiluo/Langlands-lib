import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.Index

/-! # Dimension of the augmentation submodule: averaging and nondegenerate invariant forms

For a group `G` acting linearly on a vector space `M` over a field `K`, write
`V = ⨅ g, ker (ρ g - 1)` for the fixed vectors and `I = ⨆ g, range (ρ g - 1)` for the
augmentation submodule, spanned by the vectors `ρ g x - x`. This file proves three facts.

* Averaging (`fixed_inf_augmentation_le_augmentation_of_normal`): if `H` is a normal subgroup
  of finite index invertible in `K`, then `V ⊓ I` lies in the augmentation submodule of `H`.
  The averaging operator `e = ∑ ρ r` over coset representatives `r` of `G ⧸ H` is
  multiplication by the index on `V` and maps `I` into the augmentation submodule of `H`.
  The variant `fixed_inf_augmentation_le_augmentation_comp` restricts along a homomorphism
  with normal range of finite index.
* Nondegenerate invariant forms (`finrank_augmentation_add_finrank_fixed`): if `β` is an
  invariant bilinear form on a finite-dimensional `M`, nondegenerate on the right, then `V`
  is the right orthogonal of `I` and `dim I + dim V = dim M`.
* Rank–nullity (`finrank_fixed_inf_augmentation_add_finrank_le_of_vanishing`): a surjection
  `V → E` vanishing on `V ⊓ I` gives `dim (V ⊓ I) + dim E ≤ dim V`.
-/

open Module

universe u

namespace Langlands.LinearAlgebra

variable {K M G : Type*} [Field K] [AddCommGroup M] [Module K M] [Group G]

/-- The augmentation submodule of the restriction of a linear action to a normal subgroup is
stable under the whole group. -/
theorem apply_mem_augmentation_of_normal (ρ : G →* (M ≃ₗ[K] M)) (H : Subgroup G) [H.Normal]
    (g : G) {z : M} (hz : z ∈ ⨆ h : H, LinearMap.range ((ρ h).toLinearMap - 1)) :
    ρ g z ∈ ⨆ h : H, LinearMap.range ((ρ h).toLinearMap - 1) := by
  have key : ∀ (a b : G) (x : M), ρ a (ρ b x) = ρ (a * b) x := fun a b x => by
    rw [map_mul, LinearEquiv.mul_apply]
  refine Submodule.iSup_induction _
    (motive := fun z => ρ g z ∈ ⨆ h : H, LinearMap.range ((ρ h).toLinearMap - 1)) hz ?_ ?_ ?_
  · intro h z hz
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hz
    let h' : H := ⟨g * h * g⁻¹, ‹H.Normal›.conj_mem _ h.2 g⟩
    refine Submodule.mem_iSup_of_mem h' (LinearMap.mem_range.2 ⟨ρ g x, ?_⟩)
    change ρ (g * h * g⁻¹) (ρ g x) - ρ g x = ρ g (ρ h x - x)
    rw [map_sub, key, key, inv_mul_cancel_right]
  · simp
  · intro z w hz hw
    rw [map_add]
    exact add_mem hz hw

/-- **Averaging.** Let `H` be a normal subgroup of finite index of a group `G` acting linearly
on a vector space `M`, with the index invertible in the field. Every vector fixed by `G` that
lies in the augmentation submodule of `G` lies in the augmentation submodule of `H`. -/
theorem fixed_inf_augmentation_le_augmentation_of_normal (ρ : G →* (M ≃ₗ[K] M))
    (H : Subgroup G) [H.Normal] [H.FiniteIndex] (hH : (H.index : K) ≠ 0) :
    (⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1)) ⊓
        (⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)) ≤
      ⨆ h : H, LinearMap.range ((ρ h).toLinearMap - 1) := by
  classical
  let _ : Fintype (G ⧸ H) := H.fintypeQuotientOfFiniteIndex
  set IH : Submodule K M := ⨆ h : H, LinearMap.range ((ρ h).toLinearMap - 1)
  have key : ∀ (a b : G) (x : M), ρ a (ρ b x) = ρ (a * b) x := fun a b x => by
    rw [map_mul, LinearEquiv.mul_apply]
  -- the averaging operator over a set of coset representatives
  let e : M →ₗ[K] M := ∑ q : G ⧸ H, (ρ q.out).toLinearMap
  have he : ∀ y, e y = ∑ q : G ⧸ H, ρ q.out y := fun y => by
    simp [e, LinearMap.sum_apply]
  -- `e` is invariant modulo the augmentation submodule of `H`
  have hshift : ∀ (g : G) (y : M), e (ρ g y) - e y ∈ IH := by
    intro g y
    have hre : ∑ q : G ⧸ H, ρ ((q * (g : G ⧸ H)).out) y = ∑ q : G ⧸ H, ρ q.out y :=
      Equiv.sum_comp (Equiv.mulRight (g : G ⧸ H)) (fun q => ρ q.out y)
    rw [he, he, ← hre, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun q _ => ?_
    set a := q.out
    set b := (q * (g : G ⧸ H)).out
    have hmem : b⁻¹ * (a * g) ∈ H := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.mk_mul,
        QuotientGroup.out_eq']
    have hab : ρ a (ρ g y) - ρ b y = ρ b (ρ (b⁻¹ * (a * g)) y - y) := by
      rw [map_sub, key, key, mul_inv_cancel_left]
    rw [hab]
    refine apply_mem_augmentation_of_normal ρ H b ?_
    exact Submodule.mem_iSup_of_mem (⟨_, hmem⟩ : H)
      (LinearMap.mem_range.2 ⟨y, rfl⟩)
  -- `e` maps the augmentation submodule of `G` into that of `H`
  have haug : ∀ z ∈ ⨆ g, LinearMap.range ((ρ g).toLinearMap - 1), e z ∈ IH := by
    intro z hz
    refine Submodule.iSup_induction _ (motive := fun z => e z ∈ IH) hz ?_ ?_ ?_
    · intro g z hz
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hz
      change e (ρ g x - x) ∈ IH
      rw [map_sub]
      exact hshift g x
    · simp
    · intro z w hz hw
      rw [map_add]
      exact add_mem hz hw
  -- on fixed vectors, `e` is multiplication by the index
  have hfix : ∀ y ∈ ⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1), e y = (H.index : K) • y := by
    intro y hy
    have hρ : ∀ g, ρ g y = y := fun g => by
      have h := (Submodule.mem_iInf _).1 hy g
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h
      exact h
    rw [he]
    simp only [hρ, Finset.sum_const, Finset.card_univ]
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  intro x hx
  have h1 : (H.index : K) • x ∈ IH := hfix x hx.1 ▸ haug x hx.2
  have h2 := IH.smul_mem (H.index : K)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hH, one_smul] at h2

/-- **Averaging along a homomorphism.** Let `φ : H → G` be a group homomorphism whose range is
a normal subgroup of finite index, invertible in the field, and let `G` act linearly on `M`.
Every vector fixed by `G` that lies in the augmentation submodule of `G` lies in the
augmentation submodule of the action of `H` through `φ`. -/
theorem fixed_inf_augmentation_le_augmentation_comp (ρ : G →* (M ≃ₗ[K] M)) {H : Type*}
    [Group H] (φ : H →* G) [φ.range.Normal] [φ.range.FiniteIndex]
    (hφ : (φ.range.index : K) ≠ 0) :
    (⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1)) ⊓
        (⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)) ≤
      ⨆ h : H, LinearMap.range ((ρ (φ h)).toLinearMap - 1) := by
  refine (fixed_inf_augmentation_le_augmentation_of_normal ρ φ.range hφ).trans ?_
  refine iSup_le fun h => ?_
  obtain ⟨h', hh'⟩ := h.2
  refine le_iSup_of_le h' ?_
  rw [hh']

/-- **Dimension of the augmentation submodule.** If a finite-dimensional linear
representation carries an invariant bilinear form `β` that is nondegenerate on the right,
then the augmentation submodule `I` and the fixed vectors `V` satisfy
`dim I + dim V = dim M`: indeed `V` is exactly the right orthogonal of `I`. -/
theorem finrank_augmentation_add_finrank_fixed [FiniteDimensional K M]
    (ρ : G →* (M ≃ₗ[K] M)) (β : M →ₗ[K] M →ₗ[K] K)
    (hβ : ∀ g x y, β (ρ g x) (ρ g y) = β x y)
    (hnd : ∀ y, (∀ x, β x y = 0) → y = 0) :
    finrank K (⨆ g, LinearMap.range ((ρ g).toLinearMap - 1) : Submodule K M) +
        finrank K (⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1) : Submodule K M) =
      finrank K M := by
  set I : Submodule K M := ⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)
  set V : Submodule K M := ⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1)
  let Φ : M →ₗ[K] Dual K I := I.subtype.dualMap ∘ₗ β.flip
  have hΦ : ∀ y (z : I), Φ y z = β z y := fun y z => rfl
  have hflip : Function.Surjective β.flip := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).1 ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact hnd y fun x => by
      have := LinearMap.congr_fun hy x
      simpa using this
  have hsurj : Function.Surjective Φ :=
    (LinearMap.dualMap_surjective_of_injective I.injective_subtype).comp hflip
  have hker : LinearMap.ker Φ = V := by
    ext y
    rw [LinearMap.mem_ker]
    constructor
    · intro hy
      refine (Submodule.mem_iInf _).2 fun g => ?_
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      refine sub_eq_zero.1 (hnd _ fun x => ?_)
      have hz : ρ g⁻¹ x - x ∈ I :=
        Submodule.mem_iSup_of_mem g⁻¹ (LinearMap.mem_range.2 ⟨x, rfl⟩)
      have h0 : β (ρ g⁻¹ x - x) y = 0 := by
        rw [← hΦ y ⟨_, hz⟩, hy, LinearMap.zero_apply]
      have hinv : β (ρ g⁻¹ x) y = β x (ρ g y) := by
        have key : ∀ (a b : G) (x : M), ρ a (ρ b x) = ρ (a * b) x := fun a b x => by
          rw [map_mul, LinearEquiv.mul_apply]
        rw [← hβ g, key, mul_inv_cancel, map_one]
        rfl
      rw [map_sub, LinearMap.sub_apply, hinv] at h0
      simpa [map_sub] using h0
    · intro hy
      ext z
      rw [hΦ, LinearMap.zero_apply]
      have hfix : ∀ g, ρ g y = y := fun g => by
        have h := (Submodule.mem_iInf _).1 hy g
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h
        exact h
      refine Submodule.iSup_induction _ (motive := fun z => β z y = 0) z.2 ?_ ?_ ?_
      · intro g z hz
        obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hz
        change β (ρ g x - x) y = 0
        rw [map_sub, LinearMap.sub_apply]
        conv_lhs => arg 1; rw [← hfix g]
        rw [hβ, sub_self]
      · simp
      · intro z w hz hw
        rw [map_add, LinearMap.add_apply, hz, hw, add_zero]
  have h := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at h
  exact h

/-- **Rank–nullity bound.** If `π` is a surjective linear map from a subspace `V` onto `E`
that vanishes on `V ⊓ I`, then `dim (V ⊓ I) + dim E ≤ dim V`. -/
theorem finrank_inf_add_finrank_le_of_vanishing {E : Type*} [AddCommGroup E] [Module K E]
    {V I : Submodule K M} [FiniteDimensional K V] (π : V →ₗ[K] E)
    (hπ : Function.Surjective π) (hvan : ∀ v : V, (v : M) ∈ I → π v = 0) :
    finrank K (V ⊓ I : Submodule K M) + finrank K E ≤ finrank K V := by
  have hker : ∀ z : (V ⊓ I : Submodule K M),
      Submodule.inclusion (inf_le_left : V ⊓ I ≤ V) z ∈ LinearMap.ker π := fun z => by
    rw [LinearMap.mem_ker]
    exact hvan _ z.2.2
  let f : (V ⊓ I : Submodule K M) →ₗ[K] LinearMap.ker π :=
    LinearMap.codRestrict (LinearMap.ker π) (Submodule.inclusion inf_le_left) hker
  have hf : Function.Injective f := fun z w hzw => by
    apply Submodule.inclusion_injective (inf_le_left : V ⊓ I ≤ V)
    exact congrArg Subtype.val hzw
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have h2 := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.2 hπ, finrank_top] at h2
  omega

/-- **Rank–nullity bound for fixed vectors.** If `π` is a surjective linear map from the fixed
vectors `V` of a finite-dimensional representation onto `E` that vanishes on the fixed vectors
lying in the augmentation submodule `I`, then `dim (V ⊓ I) + dim E ≤ dim V`. -/
theorem finrank_fixed_inf_augmentation_add_finrank_le_of_vanishing [FiniteDimensional K M]
    {E : Type*} [AddCommGroup E] [Module K E] (ρ : G →* (M ≃ₗ[K] M))
    (π : (⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1) : Submodule K M) →ₗ[K] E)
    (hπ : Function.Surjective π)
    (hvan : ∀ v : (⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1) : Submodule K M),
      (v : M) ∈ (⨆ g, LinearMap.range ((ρ g).toLinearMap - 1) : Submodule K M) → π v = 0) :
    finrank K ((⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1)) ⊓
        (⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)) : Submodule K M) + finrank K E ≤
      finrank K (⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1) : Submodule K M) :=
  finrank_inf_add_finrank_le_of_vanishing π hπ hvan

/-- **Averaging, as a proposition.** For every normal subgroup `H` of finite index of a group
`G` acting linearly on a vector space over a field in which the index is invertible, the
vectors fixed by `G` that lie in the augmentation submodule of `G` lie in the augmentation
submodule of `H`. -/
def FixedAugmentationAveragingStatement : Prop :=
  ∀ (K M G : Type u) [Field K] [AddCommGroup M] [Module K M] [Group G]
    (ρ : G →* (M ≃ₗ[K] M)) (H : Subgroup G) [H.Normal] [H.FiniteIndex],
    (H.index : K) ≠ 0 →
    (⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1)) ⊓
        (⨆ g, LinearMap.range ((ρ g).toLinearMap - 1)) ≤
      ⨆ h : H, LinearMap.range ((ρ h).toLinearMap - 1)

/-- The averaging statement holds. -/
theorem fixedAugmentationAveragingStatement_true : FixedAugmentationAveragingStatement :=
  fun _ _ _ _ _ _ _ ρ H _ _ hH => fixed_inf_augmentation_le_augmentation_of_normal ρ H hH

end Langlands.LinearAlgebra
