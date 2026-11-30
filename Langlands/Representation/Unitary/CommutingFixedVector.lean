import Langlands.Representation.Unitary.DiscretePart
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Common fixed vectors for two commuting subgroups in an irreducible unitary representation

Let `ρ` be a representation of a group `G` on a complex Hilbert space by maps preserving the
inner product, and let `T` be an irreducible closed invariant subspace. Suppose that `G` is the
product `H₁ H₂` of two sets of elements that commute with each other, and that `K₁ ⊆ H₁` and
`K₂ ⊆ H₂`. If `T` has a nonzero vector fixed by `K₁` and a nonzero vector fixed by `K₂`, then it
has a nonzero vector fixed by both (`exists_fixed_of_commuting`).

The proof projects orthogonally onto the closed subspace `V` of the vectors of `T` fixed by `K₂`.
This projection commutes with the action of `H₁`, so it sends the translates by `H₂` of the
`K₁`-fixed vector to vectors fixed by `K₁` and `K₂`. If all of them vanished, the vectors `w` of
`T` with `P (ρ g w) = 0` for all `g` would form a nonzero closed invariant subspace of `T`, hence
all of `T`, and the nonzero `K₂`-fixed vector of `T` would be orthogonal to itself. -/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.Analysis

variable {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A representation whose operators preserve the inner product acts by continuous maps. -/
theorem continuous_of_inner_map_map (ρ : Representation ℂ G E)
    (hρ : ∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (g : G) : Continuous (ρ g) :=
  (LinearMap.isometryOfInner (ρ g) (hρ g)).continuous

/-- The vectors of a closed subspace `T` fixed by every element of a set `K` form a closed
subspace. -/
def fixedIn (ρ : Representation ℂ G E) (T : Submodule ℂ E) (K : Set G) : Submodule ℂ E where
  carrier := {z | z ∈ T ∧ ∀ k ∈ K, ρ k z = z}
  add_mem' {a b} ha hb := ⟨T.add_mem ha.1 hb.1, fun k hk => by rw [map_add, ha.2 k hk, hb.2 k hk]⟩
  zero_mem' := ⟨T.zero_mem, fun k _ => map_zero (ρ k)⟩
  smul_mem' c a ha := ⟨T.smul_mem c ha.1, fun k hk => by rw [map_smul, ha.2 k hk]⟩

theorem mem_fixedIn {ρ : Representation ℂ G E} {T : Submodule ℂ E} {K : Set G} {z : E} :
    z ∈ fixedIn ρ T K ↔ z ∈ T ∧ ∀ k ∈ K, ρ k z = z :=
  Iff.rfl

theorem isClosed_fixedIn (ρ : Representation ℂ G E)
    (hρ : ∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {T : Submodule ℂ E}
    (hT : IsClosed (T : Set E)) (K : Set G) : IsClosed (fixedIn ρ T K : Set E) := by
  have h : (fixedIn ρ T K : Set E) = (T : Set E) ∩ ⋂ k ∈ K, {z | ρ k z = z} := by
    ext z
    simp [mem_fixedIn]
  rw [h]
  exact hT.inter (isClosed_biInter fun k _ =>
    isClosed_eq (continuous_of_inner_map_map ρ hρ k) continuous_id)

/-- The orthogonal projection onto a closed subspace invariant under `ρ a` and `ρ a⁻¹` commutes
with `ρ a`, when `ρ` preserves the inner product. -/
theorem starProjection_map_of_invariant_of_inv_invariant (ρ : Representation ℂ G E)
    (hρ : ∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (V : Submodule ℂ E)
    [V.HasOrthogonalProjection] (a : G) (ha : ∀ z ∈ V, ρ a z ∈ V)
    (ha' : ∀ z ∈ V, ρ a⁻¹ z ∈ V) (w : E) :
    V.starProjection (ρ a w) = ρ a (V.starProjection w) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (ha _ (V.starProjection_apply_mem w))
  intro u hu
  have hu' : u = ρ a (ρ a⁻¹ u) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [← map_sub, hu', hρ]
  exact Submodule.inner_left_of_mem_orthogonal (ha' u hu) (V.sub_starProjection_mem_orthogonal w)

/-- **Common fixed vectors for two commuting sets of group elements.** Let `ρ` preserve the inner
product, let `H₁` and `H₂` be sets of elements of `G` commuting with each other whose products
`a * b` exhaust `G`, and let `K₁ ⊆ H₁` and `K₂ ⊆ H₂`. If an irreducible closed invariant subspace
`T` contains a nonzero vector fixed by `K₁` and a nonzero vector fixed by `K₂`, then it contains a
nonzero vector fixed by `K₁` and by `K₂`. -/
theorem exists_fixed_of_commuting [CompleteSpace E] (ρ : Representation ℂ G E)
    (hρ : ∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {H₁ H₂ K₁ K₂ : Set G}
    (hcomm : ∀ a ∈ H₁, ∀ b ∈ H₂, a * b = b * a) (hgen : ∀ g : G, ∃ a ∈ H₁, ∃ b ∈ H₂, g = a * b)
    (hK₁ : K₁ ⊆ H₁) (hK₂ : K₂ ⊆ H₂) {T : Submodule ℂ E}
    (hT : IsIrreducibleSubrepresentation ρ T) {x : E} (hxT : x ∈ T) (hx0 : x ≠ 0)
    (hx : ∀ k ∈ K₁, ρ k x = x) {y : E} (hyT : y ∈ T) (hy0 : y ≠ 0) (hy : ∀ k ∈ K₂, ρ k y = y) :
    ∃ z ∈ T, z ≠ 0 ∧ (∀ k ∈ K₁, ρ k z = z) ∧ ∀ k ∈ K₂, ρ k z = z := by
  obtain ⟨hTc, -, hTinv, hTirr⟩ := hT
  let V := fixedIn ρ T K₂
  have hVc : IsClosed (V : Set E) := isClosed_fixedIn ρ hρ hTc K₂
  have : CompleteSpace V := hVc.completeSpace_coe
  let P := V.starProjection
  -- `V` is invariant under every element commuting with `K₂`.
  have hVinv : ∀ a : G, (∀ k ∈ K₂, a * k = k * a) → ∀ z ∈ V, ρ a z ∈ V := by
    intro a ha z hz
    refine ⟨hTinv a z hz.1, fun k hk => ?_⟩
    rw [← Module.End.mul_apply, ← map_mul, ← ha k hk, map_mul, Module.End.mul_apply, hz.2 k hk]
  have hcommP : ∀ a ∈ H₁, ∀ w : E, P (ρ a w) = ρ a (P w) := by
    intro a ha w
    refine starProjection_map_of_invariant_of_inv_invariant ρ hρ V a
      (hVinv a fun k hk => hcomm a ha k (hK₂ hk)) (hVinv a⁻¹ fun k hk => ?_) w
    have h := hcomm a ha k (hK₂ hk)
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
  by_contra hno
  push Not at hno
  -- The projections of the `H₂`-translates of `x` are fixed by `K₁` and `K₂`, so they vanish.
  have hzero : ∀ b ∈ H₂, P (ρ b x) = 0 := by
    intro b hb
    have hmem : P (ρ b x) ∈ V := V.starProjection_apply_mem _
    by_contra hne
    obtain ⟨k, hk, hk'⟩ := hno _ hmem.1 hne (fun k hk => by
      rw [← hcommP k (hK₁ hk), ← Module.End.mul_apply, ← map_mul, hcomm k (hK₁ hk) b hb,
        map_mul, Module.End.mul_apply, hx k hk])
    exact hk' (hmem.2 k hk)
  have hall : ∀ g : G, P (ρ g x) = 0 := by
    intro g
    obtain ⟨a, ha, b, hb, rfl⟩ := hgen g
    rw [map_mul, Module.End.mul_apply, hcommP a ha, hzero b hb, map_zero]
  -- The vectors of `T` whose translates are all orthogonal to `V` form a closed invariant subspace.
  let W : Submodule ℂ E :=
    { carrier := {w | w ∈ T ∧ ∀ g : G, P (ρ g w) = 0}
      add_mem' := fun {u v} hu hv => ⟨T.add_mem hu.1 hv.1, fun g => by
        rw [map_add, map_add, hu.2 g, hv.2 g, add_zero]⟩
      zero_mem' := ⟨T.zero_mem, fun g => by rw [map_zero, map_zero]⟩
      smul_mem' := fun c u hu => ⟨T.smul_mem c hu.1, fun g => by
        rw [map_smul, map_smul, hu.2 g, smul_zero]⟩ }
  have hWc : IsClosed (W : Set E) := by
    have h : (W : Set E) = (T : Set E) ∩ ⋂ g : G, {w | P (ρ g w) = 0} := by
      ext w
      simp [W]
    rw [h]
    exact hTc.inter (isClosed_iInter fun g =>
      isClosed_eq (P.continuous.comp (continuous_of_inner_map_map ρ hρ g)) continuous_const)
  have hWinv : ∀ (h : G), ∀ w ∈ W, ρ h w ∈ W := by
    intro h w hw
    refine ⟨hTinv h w hw.1, fun g => ?_⟩
    rw [← Module.End.mul_apply, ← map_mul]
    exact hw.2 (g * h)
  rcases hTirr W (fun w hw => hw.1) hWc hWinv with hW | hW
  · have hxW : x ∈ W := ⟨hxT, hall⟩
    rw [hW] at hxW
    exact hx0 ((Submodule.mem_bot ℂ).mp hxW)
  · have hyW : y ∈ W := hW ▸ hyT
    have hPy : P y = y := (Submodule.starProjection_eq_self_iff).mpr ⟨hyT, hy⟩
    have h1 := hyW.2 1
    rw [map_one, Module.End.one_apply, hPy] at h1
    exact hy0 h1

end Langlands.Analysis
