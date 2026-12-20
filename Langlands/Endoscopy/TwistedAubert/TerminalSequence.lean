import Langlands.Endoscopy.TwistedAubert.EulerTrace

/-! # Maps and short exact sequences on the last quotients -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.TraceDiagram
universe u v a b c

variable {G : Type u} [Group G] [TopologicalSpace G]
    {X Y Z : TraceDiagram.{u,v} G}

/-- A map on the underlying complexes. Compatibility with operators is separate. -/
structure ChainMap (X Y : TraceDiagram.{u,v} G) where
  map : ∀ k, (X.ρ k).IntertwiningMap (Y.ρ k)
  comm : ∀ k v, map (k+1) (X.d k v) = Y.d k (map k v)

namespace ChainMap
variable (i : ChainMap X Y) (q : ChainMap Y Z)

theorem boundary_map (m : ℕ) {x : X.V m} (hx : x ∈ X.boundary m) :
    i.map m x ∈ Y.boundary m := by
  cases m with
  | zero =>
    change x = 0 at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨w,rfl⟩ := hx
    exact ⟨i.map k w, (i.comm k w).symm⟩

theorem boundary_onto (hs : ∀ k, Function.Surjective (i.map k)) (m : ℕ)
    {y : Y.V m} (hy : y ∈ Y.boundary m) : ∃ x ∈ X.boundary m, i.map m x = y := by
  cases m with
  | zero => exact ⟨0, Submodule.zero_mem _, (map_zero _).trans (show y = 0 from hy).symm⟩
  | succ k =>
    obtain ⟨w,rfl⟩ := hy
    obtain ⟨v,rfl⟩ := hs k w
    exact ⟨X.d k v, ⟨v,rfl⟩, i.comm k v⟩

/-- A short exact sequence in all degrees. -/
structure Exact (i : ChainMap X Y) (q : ChainMap Y Z) : Prop where
  inj : ∀ k, Function.Injective (i.map k)
  ker : ∀ k, (i.map k).toLinearMap.range = (q.map k).toLinearMap.ker
  surj : ∀ k, Function.Surjective (q.map k)

variable {i q}

theorem Exact.zero (h : Exact i q) (k : ℕ) (v : X.V k) : q.map k (i.map k v) = 0 := by
  change (i.map k).toLinearMap v ∈ (q.map k).toLinearMap.ker
  rw [← h.ker]
  exact ⟨v,rfl⟩

theorem Exact.lift (h : Exact i q) (k : ℕ) (y : Y.V k) (hy : q.map k y = 0) :
    ∃ x, i.map k x = y := by
  change y ∈ (i.map k).toLinearMap.range
  rw [h.ker]
  exact hy

theorem Exact.reflect_boundary (h : Exact i q) (m : ℕ) (hy : Y.ExactBelow m)
    (hz : Z.ExactBelow m) (v : X.V m) (hv : i.map m v ∈ Y.boundary m) : v ∈ X.boundary m := by
  cases m with
  | zero => exact h.inj 0 ((show i.map 0 v = 0 from hv).trans (map_zero _).symm)
  | succ k =>
    obtain ⟨w,hw⟩ := hv
    change Y.d k w = i.map (k+1) v at hw
    have hb : q.map k w ∈ Z.boundary k := by
      rw [hz k (Nat.lt_succ_self _)]
      change Z.d k (q.map k w) = 0
      rw [← q.comm, hw, h.zero]
    obtain ⟨w',hw',he⟩ := q.boundary_onto h.surj k hb
    obtain ⟨x,hx⟩ := h.lift k (w - w') (by rw [map_sub, he, sub_self])
    rw [hy k (Nat.lt_succ_self _)] at hw'
    have hd : Y.d k w' = 0 := hw'
    refine ⟨x,h.inj (k+1) ?_⟩
    change i.map (k+1) (X.d k x) = i.map (k+1) v
    rw [i.comm, hx, map_sub, hd, sub_zero, hw]

variable {U : Type a} [AddCommGroup U] [Module ℂ U] {δ : Representation ℂ G U}
    {V : Type b} [AddCommGroup V] [Module ℂ V] {I : Representation ℂ G V}
    {W : Type c} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ G W}
    {m : ℕ} {pX : (X.ρ m).IntertwiningMap δ} {pY : (Y.ρ m).IntertwiningMap I}
    {pZ : (Z.ρ m).IntertwiningMap π}

private theorem factor (i : ChainMap X Y) (hx : X.Resolves m pX) (hy : Y.Resolves m pY)
    {x x' : X.V m} (h : pX x = pX x') : pY (i.map m x) = pY (i.map m x') := by
  have hb : x - x' ∈ X.boundary m := by
    rw [hx.2.1]
    change pX (x - x') = 0
    rw [map_sub,h,sub_self]
  have he := i.boundary_map m hb
  rw [hy.2.1] at he
  change pY (i.map m (x - x')) = 0 at he
  rwa [map_sub,map_sub,sub_eq_zero] at he

/-- Induced intertwiner on the two specified terminal representations. -/
def induced (i : ChainMap X Y) (hx : X.Resolves m pX) (hy : Y.Resolves m pY) :
    δ.IntertwiningMap I := by
  let s := (pX.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hx.2.2)).choose
  have hs (u : U) : pX (s u) = u := LinearMap.congr_fun
    (pX.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hx.2.2)).choose_spec u
  refine ⟨pY.toLinearMap.comp ((i.map m).toLinearMap.comp s), fun g => LinearMap.ext fun u => ?_⟩
  change pY (i.map m (s (δ g u))) = I g (pY (i.map m (s u)))
  rw [← pY.isIntertwining _ _, ← (i.map m).isIntertwining _ _]
  apply i.factor hx hy
  rw [pX.isIntertwining _ _,hs,hs]

theorem induced_apply (i : ChainMap X Y) (hx : X.Resolves m pX) (hy : Y.Resolves m pY)
    (x : X.V m) : i.induced hx hy (pX x) = pY (i.map m x) := by
  unfold induced
  apply i.factor hx hy
  exact LinearMap.congr_fun (pX.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hx.2.2)).choose_spec (pX x)

/-- The induced maps are short exact in any common degree where all three diagrams
resolve their specified quotients. -/
theorem Exact.induced (h : Exact i q) (hx : X.Resolves m pX) (hy : Y.Resolves m pY)
    (hz : Z.Resolves m pZ) :
    Function.Injective (i.induced hx hy) ∧
      (i.induced hx hy).toLinearMap.range = (q.induced hy hz).toLinearMap.ker ∧
      Function.Surjective (q.induced hy hz) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b he
    obtain ⟨x,rfl⟩ := hx.2.2 a
    obtain ⟨y,rfl⟩ := hx.2.2 b
    rw [induced_apply, induced_apply] at he
    have hv : i.map m (x - y) ∈ Y.boundary m := by
      rw [hy.2.1]
      change pY (i.map m (x - y)) = 0
      rw [map_sub,map_sub,he,sub_self]
    have hw := h.reflect_boundary m hy.1 hz.1 _ hv
    rw [hx.2.1] at hw
    change pX (x - y) = 0 at hw
    rwa [map_sub, sub_eq_zero] at hw
  · ext y
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨x,rfl⟩ := hx.2.2 a
      change q.induced hy hz (i.induced hx hy (pX x)) = 0
      rw [induced_apply, induced_apply, h.zero, map_zero]
    · intro hq
      obtain ⟨v,rfl⟩ := hy.2.2 y
      change q.induced hy hz (pY v) = 0 at hq
      rw [induced_apply] at hq
      have hb : q.map m v ∈ Z.boundary m := by rw [hz.2.1]; exact hq
      obtain ⟨w,hw,he⟩ := q.boundary_onto h.surj m hb
      obtain ⟨x,hx'⟩ := h.lift m (v - w) (by rw [map_sub,he,sub_self])
      rw [hy.2.1] at hw
      have hw' : pY w = 0 := hw
      refine ⟨pX x, ?_⟩
      change i.induced hx hy (pX x) = pY v
      rw [induced_apply, hx', map_sub, hw', sub_zero]
  · intro w
    obtain ⟨z,rfl⟩ := hz.2.2 w
    obtain ⟨y,rfl⟩ := h.surj m z
    exact ⟨pY y, q.induced_apply hy hz y⟩

end ChainMap
end Langlands.Endoscopy.TwistedAubert.TraceDiagram
