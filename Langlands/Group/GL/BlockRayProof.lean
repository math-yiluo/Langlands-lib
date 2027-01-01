import Langlands.Group.GL.BlockRay
import Langlands.BaseChange.TwistedLocalDescent.BlockIntertwiner
import Langlands.Representation.Conductor.SphericalCyclicity.Lattice

open Filter Topology

namespace Langlands.GeneralLinear.BlockShape

open Conductor Conductor.SphericalCyclicity BaseChange BaseChange.TwistedLocalDescent

universe u

variable {F : Type u} [Field F] [ValuativeRel F] {n : ℕ} (B : BlockShape n) {π : Fˣ}
    (hπ : Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) π)

local notation "v" => ValuativeRel.valuation F
local notation "G" => GeneralLinear n F
local notation "M" => Matrix (Fin n) (Fin n) F
local notation "Γ" => ValuativeRel.ValueGroupWithZero F

private def SmallPair (π : Fˣ) (x y : G) (i j : Fin B.length) : Prop :=
  ∀ (r s : Fin (B.size i)) (t u : Fin (B.size j)),
    v (x (B.index i r) (B.index i s) * y (B.index j t) (B.index j u)) ≤ v (π : F)

private theorem block_bound {x y : G} (hx : x ∈ B.leviSubgroup F) (hy : y ∈ B.leviSubgroup F)
    (D : M) (i j : Fin B.length) (c : Γ)
    (hD : ∀ s t, v (D (B.index i s) (B.index j t)) ≤ c)
    (hxy : ∀ s t, D (B.index i s) (B.index j t) ≠ 0 → B.SmallPair π x y i j)
    (r : Fin (B.size i)) (u : Fin (B.size j)) :
    v (((x : M) * D * (y : M)) (B.index i r) (B.index j u)) ≤ v (π : F) * c := by
  rw [mul_apply_index B]
  apply (v).map_sum_le
  intro l _
  apply (v).map_sum_le
  intro t _
  by_cases hl : l = j
  · subst l
    rw [mul_apply_index B, Finset.sum_mul]
    apply (v).map_sum_le
    intro k _
    rw [Finset.sum_mul]
    apply (v).map_sum_le
    intro s _
    by_cases hk : i = k
    · subst k
      by_cases hz : D (B.index i s) (B.index j t) = 0
      · rw [hz, mul_zero, zero_mul, map_zero]
        exact zero_le
      rw [mul_right_comm, map_mul]
      exact mul_le_mul' (hxy s t hz r s t u) (hD s t)
    rw [(mem_leviSubgroup_iff_offBlock_eq_zero B x).mp hx i k r s hk, zero_mul, zero_mul, map_zero]
    exact zero_le
  rw [(mem_leviSubgroup_iff_offBlock_eq_zero B y).mp hy l j t u hl, mul_zero, map_zero]
  exact zero_le

include hπ in
private theorem fixed_block_zero {x y : G} (hx : x ∈ B.leviSubgroup F)
    (hy : y ∈ B.leviSubgroup F) (g : G) (hg : x * g * y = g)
    (i j : Fin B.length) (hxy : B.SmallPair π x y i j)
    (a : Fin (B.size i)) (b : Fin (B.size j)) : g (B.index i a) (B.index j b) = 0 := by
  let f := fun p : Fin (B.size i) × Fin (B.size j) => v (g (B.index i p.1) (B.index j p.2))
  obtain ⟨⟨r,u⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ f ⟨(a,b), Finset.mem_univ _⟩
  have h := B.block_bound hx hy (g : M) i j (f (r,u))
    (fun s t => hmax (s,t) (Finset.mem_univ _)) (fun _ _ _ => hxy) r u
  change v ((x * g * y) (B.index i r) (B.index j u)) ≤ _ at h
  rw [hg] at h
  apply (v).zero_iff.mp
  refine le_antisymm ((hmax (a,b) (Finset.mem_univ _)).trans ?_) zero_le
  by_contra! hp
  exact (not_lt_of_ge h) ((mul_lt_mul_of_pos_right hπ.1 hp).trans_eq (one_mul _))

private theorem smallPair_swap {x y : G} {i j : Fin B.length}
    (h : B.SmallPair π x y i j) : B.SmallPair π y x j i := by
  intro r s t u
  rw [mul_comm]
  exact h t u r s

include hπ in
private theorem conjugator_mem {x y : G} (hx : x ∈ B.leviSubgroup F)
    (hy : y ∈ B.leviSubgroup F)
    (hxy : ∀ i j, i < j → B.SmallPair π x y⁻¹ i j)
    (hyx : ∀ i j, i < j → B.SmallPair π y x⁻¹ i j)
    (g : G) (hg : x * g = g * y) : g ∈ B.leviSubgroup F := by
  rw [mem_leviSubgroup_iff_offBlock_eq_zero]
  intro i j r s hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact B.fixed_block_zero hπ hx ((B.leviSubgroup F).inv_mem hy) g
      (by rw [hg, mul_inv_cancel_right]) i j (hxy i j h) r s
  · exact B.fixed_block_zero hπ ((B.leviSubgroup F).inv_mem hx) hy g
      (by rw [mul_assoc, ← hg, inv_mul_cancel_left]) i j (B.smallPair_swap (hyx j i h)) r s

private def Bound (g : G) (c : Γ) : Prop :=
  ∀ r s, v (g r s - (1 : M) r s) ≤ c

private theorem conj_bound {x g : G} {c : Γ} (hx : x ∈ B.leviSubgroup F)
    (hD : Bound g c)
    (hdiag : ∀ i r s, g (B.index i r) (B.index i s) = if r = s then 1 else 0)
    (hp : ∀ i j r s, i ≠ j → g (B.index i r) (B.index j s) ≠ 0 → B.SmallPair π x x⁻¹ i j) :
    Bound (x * g * x⁻¹) (v (π : F) * c) := by
  have he : ((x * g * x⁻¹ : G) : M) - 1 = (x : M) * ((g : M) - 1) * (x⁻¹ : G).val := by
    rw [mul_sub, mul_one, sub_mul, Units.val_mul, Units.val_mul, Units.mul_inv]
  intro a b
  change v ((((x * g * x⁻¹ : G) : M) - 1) a b) ≤ _
  rw [he]
  obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective a
  obtain ⟨⟨j, u⟩, rfl⟩ := B.indexEquiv.surjective b
  refine B.block_bound hx ((B.leviSubgroup F).inv_mem hx) ((g : M) - 1) i j c
    (fun s t => hD _ _) ?_ r u
  intro s t h
  by_cases hne : i = j
  · subst j
    simp only [Matrix.sub_apply, hdiag, Matrix.one_apply, (B.index i).injective.eq_iff,
      sub_self, ne_eq, not_true_eq_false] at h
  have hne' : B.index i s ≠ B.index j t := fun e =>
    hne (congrArg Sigma.fst (B.indexEquiv.injective e))
  exact hp i j s t hne (by simpa only [Matrix.sub_apply, Matrix.one_apply_ne hne', sub_zero] using h)

private theorem upper_bound {x g : G} {c : Γ} (hx : x ∈ B.leviSubgroup F)
    (hp : ∀ i j, i < j → B.SmallPair π x x⁻¹ i j) (hg : g ∈ B.unipotentSubgroup F)
    (hD : Bound g c) : Bound (x * g * x⁻¹) (v (π : F) * c) := by
  obtain ⟨h1, h2⟩ := (B.mem_unipotentSubgroup_iff F g).mp hg
  refine B.conj_bound hx hD h2 ?_
  intro i j r s hne hnz
  exact hp i j (lt_of_le_of_ne (le_of_not_gt fun h =>
    hnz ((B.mem_parabolic_iff F g).mp h1 i j r s h)) hne)

private theorem lower_bound {x g : G} {c : Γ} (hx : x ∈ B.leviSubgroup F)
    (hp : ∀ i j, i < j → B.SmallPair π x x⁻¹ i j) (hg : g ∈ B.oppositeUnipotentSubgroup F)
    (hD : Bound g c) : Bound (x⁻¹ * g * x) (v (π : F) * c) := by
  obtain ⟨h1, h2⟩ := (B.mem_oppositeUnipotentSubgroup_iff F g).mp hg
  suffices Bound (x⁻¹ * g * (x⁻¹)⁻¹) (v (π : F) * c) by simpa only [inv_inv] using this
  refine B.conj_bound ((B.leviSubgroup F).inv_mem hx) hD h2 ?_
  intro i j r s hne hnz
  rw [inv_inv]
  exact B.smallPair_swap (hp j i (lt_of_le_of_ne (le_of_not_gt fun h =>
    hnz ((B.mem_oppositeParabolic_iff F g).mp h1 i j r s h)) hne.symm))

include hπ in
private theorem mem_level_iff (g : G) (d : ℕ) : g ∈ rankPrincipalLevel F n d ↔
    Bound g (v (π : F) ^ d) ∧ Bound g⁻¹ (v (π : F) ^ d) := by
  cases n with
  | zero =>
    rw [eq_one_of_rank_zero F g]
    exact iff_of_true (Subgroup.one_mem _) ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
  | succ m =>
    rw [rankPrincipalLevel_succ]
    exact mem_principalLevelSubgroup_iff hπ g

include hπ in
private theorem level_succ {x : G} (H : Subgroup G)
    (h : ∀ g ∈ H, ∀ c, Bound g c → Bound (x * g * x⁻¹) (v (π : F) * c))
    (d : ℕ) (g : G) (hg : g ∈ rankPrincipalLevel F n d ⊓ H) :
    x * g * x⁻¹ ∈ rankPrincipalLevel F n (d + 1) := by
  obtain ⟨h1, h2⟩ := (mem_level_iff hπ g d).mp hg.1
  rw [mem_level_iff hπ, pow_succ']
  refine ⟨h g hg.2 _ h1, ?_⟩
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using h g⁻¹ (H.inv_mem hg.2) _ h2

include hπ in
private theorem eventually_bound (g : G) : ∀ᶠ e : ℤ in atBot, Bound g (v (π : F) ^ e) := by
  unfold Bound
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : g i j - (1 : M) i j = 0
  · exact Eventually.of_forall fun _ => by rw [h, map_zero]; exact zero_le
  obtain ⟨m, hm⟩ := hπ.2 _ h
  have hp : 0 < v (π : F) := lt_of_le_of_ne zero_le ((v).ne_zero_iff.mpr π.ne_zero).symm
  filter_upwards [eventually_le_atBot m] with e he
  rw [hm]
  exact (zpow_le_zpow_iff_right_of_lt_one₀ hp hπ.1).mpr he

private theorem pow_bound {x g : G} (hx : x ∈ B.leviSubgroup F)
    (hp : ∀ i j, i < j → B.SmallPair π x x⁻¹ i j) (hg : g ∈ B.unipotentSubgroup F)
    {e : ℤ} (hD : Bound g (v (π : F) ^ e)) (r : ℕ) :
    Bound (x ^ r * g * (x ^ r)⁻¹) (v (π : F) ^ (e + r : ℤ)) := by
  induction r with
  | zero => simpa using hD
  | succ r ih =>
    have hr := B.leviSubgroup_le_normalizer_unipotentSubgroup F ((B.leviSubgroup F).pow_mem hx r)
    have hh := B.upper_bound hx hp ((Subgroup.mem_normalizer_iff.mp hr g).mp hg) ih
    rw [pow_succ', mul_inv_rev, Nat.cast_succ, ← add_assoc,
        zpow_add₀ ((v).ne_zero_iff.mpr π.ne_zero), zpow_one, mul_comm (_ ^ (_ : ℤ))]
    simpa only [mul_assoc] using hh

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

include hπ in
private theorem upper_tendsto {x g : G} (hx : x ∈ B.leviSubgroup F)
    (hp : ∀ i j, i < j → B.SmallPair π x x⁻¹ i j) (hg : g ∈ B.unipotentSubgroup F) :
    Tendsto (fun r : ℕ => x ^ r * g * (x ^ r)⁻¹) atTop (𝓝 1) := by
  obtain ⟨e, he, hei⟩ := ((eventually_bound hπ g).and (eventually_bound hπ g⁻¹)).exists
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨d, _, hsub⟩ := exists_pos_rankPrincipalLevel_subset F n hU
  filter_upwards [eventually_ge_atTop ((d : ℤ) - e).toNat] with r hr
  apply hsub
  have hv : 0 < v (π : F) := lt_of_le_of_ne zero_le ((v).ne_zero_iff.mpr π.ne_zero).symm
  have hle : v (π : F) ^ (e + r : ℤ) ≤ v (π : F) ^ d := by
    rw [← zpow_natCast]
    exact (zpow_le_zpow_iff_right_of_lt_one₀ hv hπ.1).mpr (by omega)
  refine (mem_level_iff hπ _ d).mpr ⟨fun i j => (B.pow_bound hx hp hg he r i j).trans hle, ?_⟩
  have hi := B.pow_bound hx hp ((B.unipotentSubgroup F).inv_mem hg) hei r
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using
    (show Bound (x ^ r * g⁻¹ * (x ^ r)⁻¹) (v (π : F) ^ d) from fun i j => (hi i j).trans hle)

include hπ in
private theorem uniform_entry {S : Set G} (hS : IsCompact S) (a b c d : Fin n) :
    ∀ᶠ z : F in 𝓝 0, ∀ p ∈ S ×ˢ S, v (z * (p.1 a b * p.2⁻¹ c d)) ≤ v (π : F) := by
  apply (hS.prod hS).eventually_forall_of_forall_eventually
  intro p _
  let f : F × G × G → F := fun w => w.1 * (w.2.1 a b * w.2.2⁻¹ c d)
  have hf : Continuous f := by
    unfold f
    fun_prop
  have h0 : f (0, p) ∈ {x : F | v x < 1} := by
    simp [f]
  filter_upwards [(hf.continuousAt (x := (0,p))).eventually
    ((isOpen_ball_one hπ).eventually_mem h0)] with w hw
  exact (val_lt_one_iff_le_uniformizer hπ _).mp hw

include hπ in
private theorem uniform_pairs (a : ℕ → Fin B.length → Fˣ)
    (ha : ∀ i j, i < j → Tendsto (fun k => ((a k i * (a k j)⁻¹ : Fˣ) : F)) atTop (𝓝 0))
    {S : Set G} (hS : IsCompact S) :
    ∀ᶠ k in atTop, ∀ i j, i < j → ∀ x ∈ S, ∀ y ∈ S,
      B.SmallPair π (B.blockScalar F (a k) * x) (B.blockScalar F (a k) * y)⁻¹ i j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i < j
  · have h : ∀ᶠ k in atTop, ∀ r s t u, ∀ p ∈ S ×ˢ S,
        v (((a k i * (a k j)⁻¹ : Fˣ) : F) * (p.1 (B.index i r) (B.index i s) *
          p.2⁻¹ (B.index j t) (B.index j u))) ≤ v (π : F) := by
      refine eventually_all.mpr fun r => eventually_all.mpr fun s =>
        eventually_all.mpr fun t => eventually_all.mpr fun u => ?_
      exact (ha i j hij).eventually (uniform_entry hπ hS _ _ _ _)
    filter_upwards [h] with k hk
    intro _ x hx y hy r s t u
    rw [B.blockScalar_mul_apply, mul_inv_rev, ← map_inv, B.mul_blockScalar_apply, Pi.inv_apply]
    have hval := hk r s t u (x,y) ⟨hx,hy⟩
    rw [Units.val_mul, mul_mul_mul_comm, mul_comm (↑((a k j)⁻¹) : F)] at hval
    exact hval
  · exact Eventually.of_forall fun _ h => (hij h).elim

/-- Compact perturbations of sufficiently separated block scalars have strict
contraction on every radical level and force conjugators into the Levi. -/
theorem blockRay : BlockRayStatement.{u} := by
  intro F _ _ _ _ n B π hπ a ha S hS hLevi
  filter_upwards [B.uniform_pairs hπ a ha hS] with k hk
  have hmem : ∀ x ∈ S, B.blockScalar F (a k) * x ∈ B.leviSubgroup F :=
    fun _ hx => (B.leviSubgroup F).mul_mem (B.blockScalar_mem_leviSubgroup F (a k)) (hLevi hx)
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact B.conjugator_mem hπ (hmem x hx) (hmem y hy) (fun i j h => hk i j h x hx y hy)
      (fun i j h => hk i j h y hy x hx)
  · rintro _ ⟨x,hx,rfl⟩
    have hp := fun i j h => hk i j h x hx x hx
    refine ⟨level_succ hπ (B.unipotentSubgroup F) (fun _ hg _ =>
      B.upper_bound (hmem x hx) hp hg), ?_, fun _ hg => B.upper_tendsto hπ (hmem x hx) hp hg⟩
    have hl := level_succ hπ (x := (B.blockScalar F (a k) * x)⁻¹)
      (B.oppositeUnipotentSubgroup F) (by
        intro g hg c hD
        rw [inv_inv]
        exact B.lower_bound (hmem x hx) hp hg hD)
    simpa only [inv_inv] using hl

end Langlands.GeneralLinear.BlockShape
