import Langlands.Endoscopy.Weighted.CentralizerCover

/-! # Weights of a Levi subgroup and of its preimage in the simply connected cover

Waldspurger 2009, §4.4, p. 147: for `l ∈ L_sc(F)`, `v^L_R(l) = v^{L_sc}_{R_sc}(l)`. The
comparison `IsLeviCoverComparison e Rs as R a` asks only that the range of `e` contain
`(centralSpace R)ᗮ`. Projecting a point of `E` to the range of `e` changes it by a central
vector (`IsLeviCoverComparison.exists_pullback`), and this replaces the surjectivity onto
`(centralSpace R)ᗮ` used for `IsCoverComparison`. The roots, Levi spaces, chambers and positive
orthogonal sets of `R` and `Rs` then correspond, `e` restricts to an isometry of the relative
spaces, and `weightHull` gives the equality of weights. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v v' w'

attribute [local instance] twistedHeightTopology

namespace IsLeviCoverComparison

variable {E' E : Type w'} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {e : E' →ₗᵢ[ℝ] E} {Rs : Finset E'} {as : Submodule ℝ E'} {R : Finset E}
  {a : Submodule ℝ E}

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem mem_roots_iff (hc : IsLeviCoverComparison e Rs as R a) {α : E} :
    α ∈ R ↔ ∃ β ∈ Rs, e β = α := by
  have h := congrArg (fun s : Set E => α ∈ s) hc.roots
  simp only [Set.mem_image, Finset.mem_coe] at h
  exact (Eq.to_iff h).symm

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem map_mem_roots (hc : IsLeviCoverComparison e Rs as R a) {β : E'} (hβ : β ∈ Rs) :
    e β ∈ R :=
  hc.mem_roots_iff.mpr ⟨β, hβ, rfl⟩

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem mem_levi_iff (hc : IsLeviCoverComparison e Rs as R a) {x : E'} :
    x ∈ as ↔ e x ∈ a := by
  rw [hc.levi]; rfl

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem exists_eq_of_mem_orthogonal (hc : IsLeviCoverComparison e Rs as R a) {y : E}
    (hy : y ∈ (centralSpace R)ᗮ) : ∃ x, e x = y :=
  LinearMap.mem_range.mp (hc.range hy)

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
/-- `e x` lies in the central space of `R` exactly when `x` lies in the central space of `Rs`. -/
theorem map_mem_centralSpace_iff (hc : IsLeviCoverComparison e Rs as R a) {x : E'} :
    e x ∈ centralSpace R ↔ x ∈ centralSpace Rs := by
  rw [mem_centralSpace_iff, mem_centralSpace_iff]
  constructor
  · intro h β hβ
    rw [← LinearIsometry.inner_map_map e]
    exact h _ (hc.map_mem_roots hβ)
  · intro h α hα
    obtain ⟨β, hβ, rfl⟩ := hc.mem_roots_iff.mp hα
    rw [LinearIsometry.inner_map_map]
    exact h β hβ

omit [FiniteDimensional ℝ E'] in
/-- For every `y ∈ E` there is `x ∈ E'` with `⟪e z, y⟫ = ⟪z, x⟫` for all `z` (`e x` is the
projection of `y` to the range of `e`), and `y - e x` is central. -/
theorem exists_pullback (hc : IsLeviCoverComparison e Rs as R a) (y : E) :
    ∃ x : E', (∀ z, ⟪e z, y⟫ = ⟪z, x⟫) ∧ y - e x ∈ centralSpace R := by
  set K := LinearMap.range e.toLinearMap
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (K.starProjection_apply_mem y)
  have hx' : e x = K.starProjection y := hx
  refine ⟨x, fun z => ?_, ?_⟩
  · have hz : e z ∈ K := LinearMap.mem_range_self e.toLinearMap z
    calc ⟪e z, y⟫ = ⟪K.starProjection (e z), y⟫ := by
          rw [Submodule.starProjection_eq_self_iff.mpr hz]
      _ = ⟪e z, K.starProjection y⟫ := Submodule.inner_starProjection_left_eq_right K _ _
      _ = ⟪z, x⟫ := by rw [← hx', LinearIsometry.inner_map_map]
  · have hle : Kᗮ ≤ centralSpace R := by
      have h := Submodule.orthogonal_le hc.range
      rwa [Submodule.orthogonal_orthogonal] at h
    rw [hx']
    exact hle (K.sub_starProjection_mem_orthogonal y)

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
/-- If `y ∈ a` and `y - e x` is central, then `x ∈ as`. -/
theorem mem_levi_of_sub_mem (hc : IsLeviCoverComparison e Rs as R a) (ha : IsLeviSpace R a)
    {y : E} {x : E'} (hy : y ∈ a) (hx : y - e x ∈ centralSpace R) : x ∈ as := by
  rw [hc.mem_levi_iff]
  have h := a.sub_mem hy (GMFamily.centralSpace_le_of_isLeviSpace ha hx)
  rwa [sub_sub_cancel] at h

/-- A root restricts to zero on `as` exactly when its image restricts to zero on `a`. -/
theorem restrictedRoot_eq_zero_iff (hc : IsLeviCoverComparison e Rs as R a)
    (ha : IsLeviSpace R a) (β : E') :
    restrictedRoot as β = 0 ↔ restrictedRoot a (e β) = 0 := by
  rw [restrictedRoot_eq_zero_iff_forall_inner, restrictedRoot_eq_zero_iff_forall_inner]
  constructor
  · intro h y hy
    obtain ⟨x, hx, hxc⟩ := hc.exists_pullback y
    rw [hx]
    exact h x (hc.mem_levi_of_sub_mem ha hy hxc)
  · intro h x hx
    rw [← LinearIsometry.inner_map_map e]
    exact h _ (hc.mem_levi_iff.mp hx)

theorem isRegular_map (hc : IsLeviCoverComparison e Rs as R a) (ha : IsLeviSpace R a)
    {x : E'} (hx : IsRegular Rs as x) : IsRegular R a (e x) := by
  refine ⟨hc.mem_levi_iff.mp hx.1, fun α hα hne => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := hc.mem_roots_iff.mp hα
  rw [LinearIsometry.inner_map_map]
  exact hx.2 β hβ fun h0 => hne ((hc.restrictedRoot_eq_zero_iff ha β).mp h0)

/-- Every regular point of `a` has the chamber of a regular point of `as`. -/
theorem exists_isRegular_posSet_eq (hc : IsLeviCoverComparison e Rs as R a)
    (ha : IsLeviSpace R a) {h : E} (hh : IsRegular R a h) :
    ∃ x, IsRegular Rs as x ∧ posSet R (e x) = posSet R h := by
  obtain ⟨x, hx, hxc⟩ := hc.exists_pullback h
  have hpair (α : E) (hα : α ∈ R) : ⟪α, e x⟫ = ⟪α, h⟫ := by
    obtain ⟨β, -, rfl⟩ := hc.mem_roots_iff.mp hα
    rw [LinearIsometry.inner_map_map, hx]
  refine ⟨x, ⟨hc.mem_levi_of_sub_mem ha hh.1 hxc, fun β hβ hne => ?_⟩, ?_⟩
  · rw [← hx β]
    exact hh.2 _ (hc.map_mem_roots hβ) fun h0 => hne ((hc.restrictedRoot_eq_zero_iff ha β).mpr h0)
  · ext α
    simp only [mem_posSet_iff]
    exact and_congr_right fun hα => by rw [hpair α hα]

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
/-- `Rs` is a root set when `R` is. -/
theorem isRootSet (hc : IsLeviCoverComparison e Rs as R a) (hR : IsRootSet R) :
    IsRootSet Rs := by
  refine ⟨fun h0 => hR.1 (by simpa using hc.map_mem_roots h0), fun α hα β hβ => ?_,
    fun α hα β hβ => ?_⟩
  · obtain ⟨g, hg, hge⟩ := hc.mem_roots_iff.mp
      (hR.2.1 _ (hc.map_mem_roots hα) _ (hc.map_mem_roots hβ))
    have he : g = β - (2 * ⟪β, α⟫ / ⟪α, α⟫) • α := by
      apply e.injective
      rw [hge, map_sub, map_smul, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map]
    exact he ▸ hg
  · simpa only [LinearIsometry.inner_map_map] using
      hR.2.2 _ (hc.map_mem_roots hα) _ (hc.map_mem_roots hβ)

omit [FiniteDimensional ℝ E'] in
/-- `as` is a Levi space for `Rs` when `a` is one for `R`. -/
theorem isLeviSpace (hc : IsLeviCoverComparison e Rs as R a) (ha : IsLeviSpace R a) :
    IsLeviSpace Rs as := by
  obtain ⟨h₀, rfl⟩ := ha
  obtain ⟨x₀, hx₀, -⟩ := hc.exists_pullback h₀
  refine ⟨x₀, ?_⟩
  ext y
  rw [hc.mem_levi_iff, mem_leviSpaceOf_iff, mem_leviSpaceOf_iff]
  constructor
  · intro h β hβ h0
    rw [← LinearIsometry.inner_map_map e]
    exact h _ (hc.map_mem_roots hβ) ((hx₀ β).trans h0)
  · intro h α hα h0
    obtain ⟨β, hβ, rfl⟩ := hc.mem_roots_iff.mp hα
    rw [LinearIsometry.inner_map_map]
    exact h β hβ ((hx₀ β).symm.trans h0)

/-- The inclusion of `as` into `a` induced by `e`. -/
def leviMap (hc : IsLeviCoverComparison e Rs as R a) : as →ₗ[ℝ] a :=
  (e.toLinearMap.comp as.subtype).codRestrict a fun x =>
    (hc.mem_levi_iff (x := (x : E'))).mp x.2

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem leviMap_apply (hc : IsLeviCoverComparison e Rs as R a) (x : as) :
    (hc.leviMap x : E) = e x :=
  rfl

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem leviMap_injective (hc : IsLeviCoverComparison e Rs as R a) :
    Function.Injective hc.leviMap := fun _ _ h =>
  Subtype.ext (e.injective (congrArg Subtype.val h))

/-- Restriction of roots commutes with `e`: the restriction to `a` of `e β` is the image of
the restriction to `as` of `β`. -/
theorem restrictedRoot_map (hc : IsLeviCoverComparison e Rs as R a) (ha : IsLeviSpace R a)
    (β : E') : restrictedRoot a (e β) = hc.leviMap (restrictedRoot as β) := by
  apply Subtype.ext
  rw [leviMap_apply]
  change a.starProjection (e β) = e (as.starProjection β)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hc.mem_levi_iff.mp (Submodule.coe_mem (as.orthogonalProjectionOnto β))) fun w hw => ?_
  obtain ⟨z, hz, hzc⟩ := hc.exists_pullback w
  rw [← map_sub, hz]
  exact Submodule.starProjection_inner_eq_zero β z (hc.mem_levi_of_sub_mem ha hw hzc)

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem map_mem_posSet_iff (hc : IsLeviCoverComparison e Rs as R a) {β x : E'} :
    e β ∈ posSet R (e x) ↔ β ∈ posSet Rs x := by
  rw [mem_posSet_iff, mem_posSet_iff, LinearIsometry.inner_map_map]
  refine and_congr_left fun _ => ⟨fun h => ?_, hc.map_mem_roots⟩
  obtain ⟨g, hg, he⟩ := hc.mem_roots_iff.mp h
  exact e.injective he ▸ hg

theorem map_mem_restrictedRoots_iff (hc : IsLeviCoverComparison e Rs as R a)
    (ha : IsLeviSpace R a) {x : E'} {v : as} :
    hc.leviMap v ∈ restrictedRoots a (posSet R (e x)) ↔
      v ∈ restrictedRoots as (posSet Rs x) := by
  simp only [restrictedRoots, Finset.mem_image]
  constructor
  · rintro ⟨α, hα, he⟩
    obtain ⟨β, hβ, rfl⟩ := hc.mem_roots_iff.mp (Finset.mem_filter.mp hα).1
    rw [hc.restrictedRoot_map ha] at he
    exact ⟨β, hc.map_mem_posSet_iff.mp hα, hc.leviMap_injective he⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨e β, hc.map_mem_posSet_iff.mpr hβ, hc.restrictedRoot_map ha β⟩

theorem exists_eq_of_mem_restrictedRoots (hc : IsLeviCoverComparison e Rs as R a)
    (ha : IsLeviSpace R a) {x : E'} {w : a} (hw : w ∈ restrictedRoots a (posSet R (e x))) :
    ∃ v, hc.leviMap v = w := by
  simp only [restrictedRoots, Finset.mem_image] at hw
  obtain ⟨α, hα, rfl⟩ := hw
  obtain ⟨β, -, rfl⟩ := hc.mem_roots_iff.mp (Finset.mem_filter.mp hα).1
  exact ⟨restrictedRoot as β, (hc.restrictedRoot_map ha β).symm⟩

theorem map_mem_simpleRoots_iff (hc : IsLeviCoverComparison e Rs as R a)
    (ha : IsLeviSpace R a) {x : E'} {v : as} :
    hc.leviMap v ∈ simpleRoots a (posSet R (e x)) ↔ v ∈ simpleRoots as (posSet Rs x) := by
  simp only [simpleRoots, Finset.mem_filter]
  rw [hc.map_mem_restrictedRoots_iff ha]
  refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
  · rintro ⟨u, hu, w, hw, he⟩
    obtain ⟨u', rfl⟩ := hc.exists_eq_of_mem_restrictedRoots ha hu
    obtain ⟨w', rfl⟩ := hc.exists_eq_of_mem_restrictedRoots ha hw
    rw [← map_add] at he
    exact ⟨u', (hc.map_mem_restrictedRoots_iff ha).mp hu, w',
      (hc.map_mem_restrictedRoots_iff ha).mp hw, hc.leviMap_injective he⟩
  · rintro ⟨u', hu', w', hw', rfl⟩
    exact ⟨hc.leviMap u', (hc.map_mem_restrictedRoots_iff ha).mpr hu', hc.leviMap w',
      (hc.map_mem_restrictedRoots_iff ha).mpr hw', map_add _ _ _⟩

/-- `e` carries adjacent chambers of `as` to adjacent chambers of `a`. -/
theorem isAdjacentAlong_map (hc : IsLeviCoverComparison e Rs as R a) (ha : IsLeviSpace R a)
    {x x' : E'} {v : as} (h : IsAdjacentAlong Rs as (posSet Rs x) (posSet Rs x') v) :
    IsAdjacentAlong R a (posSet R (e x)) (posSet R (e x')) (hc.leviMap v) := by
  refine ⟨(hc.map_mem_simpleRoots_iff ha).mpr h.1, ?_, fun α hα hne => ?_⟩
  · rw [← map_neg]
    exact (hc.map_mem_simpleRoots_iff ha).mpr h.2.1
  · obtain ⟨β, hβ, rfl⟩ := hc.mem_roots_iff.mp hα
    rw [hc.map_mem_posSet_iff, hc.map_mem_posSet_iff]
    refine h.2.2 β hβ fun t ht => hne t ?_
    rw [hc.restrictedRoot_map ha, ht, map_smul]

/-- Positivity of the negative heights transfers from `a` to `as` when `e` carries the
heights of the chambers of `as` to those of the corresponding chambers of `a`. -/
theorem isPositiveOrthogonalSet (hc : IsLeviCoverComparison e Rs as R a)
    (ha : IsLeviSpace R a) {Hs : Finset E' → as} {H : Finset E → a}
    (hH : IsPositiveOrthogonalSet R a (-H))
    (hheight : ∀ x, IsRegular Rs as x → e (Hs (posSet Rs x) : E') = (H (posSet R (e x)) : E)) :
    IsPositiveOrthogonalSet Rs as (-Hs) := by
  intro S hS S' hS' v hv
  obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hS
  obtain ⟨x', hx', rfl⟩ := mem_parabolics_iff.mp hS'
  obtain ⟨r, hr, he⟩ := hH _ (mem_parabolics_iff.mpr ⟨e x, hc.isRegular_map ha hx, rfl⟩) _
    (mem_parabolics_iff.mpr ⟨e x', hc.isRegular_map ha hx', rfl⟩) _ (hc.isAdjacentAlong_map ha hv)
  refine ⟨r, hr, Subtype.ext (e.injective ?_)⟩
  have he' := congrArg (fun y : a => (y : E)) he
  simp only [Pi.neg_apply, Submodule.coe_sub, Submodule.coe_neg, Submodule.coe_smul, map_sub,
    map_neg, map_smul] at he' ⊢
  rw [hheight x hx, hheight x' hx', he', leviMap_apply]

omit [FiniteDimensional ℝ E'] in
/-- `x` lies in the relative space of `Rs` in `as` exactly when `e x` lies in the relative space
of `R` in `a`. -/
theorem mem_relativeSpace_iff (hc : IsLeviCoverComparison e Rs as R a) {x : E'} :
    x ∈ relativeSpace Rs as ↔ e x ∈ relativeSpace R a := by
  change x ∈ as ⊓ (centralSpace Rs)ᗮ ↔ e x ∈ a ⊓ (centralSpace R)ᗮ
  rw [Submodule.mem_inf, Submodule.mem_inf, hc.mem_levi_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [Submodule.mem_orthogonal] at h ⊢
    intro c hcR
    obtain ⟨z, hz, hzc⟩ := hc.exists_pullback c
    have hzR : z ∈ centralSpace Rs := by
      rw [← hc.map_mem_centralSpace_iff]
      have h' := (centralSpace R).sub_mem hcR hzc
      rwa [sub_sub_cancel] at h'
    rw [real_inner_comm, hz, real_inner_comm]
    exact h z hzR
  · rw [Submodule.mem_orthogonal] at h ⊢
    intro c hcs
    rw [← LinearIsometry.inner_map_map e]
    exact h _ (hc.map_mem_centralSpace_iff.mpr hcs)

/-- The isometry of relative spaces induced by `e`. -/
def relativeIsometry (hc : IsLeviCoverComparison e Rs as R a) :
    relativeSpace Rs as ≃ₗᵢ[ℝ] relativeSpace R a :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (e.toLinearMap.comp (relativeSpace Rs as).subtype).codRestrict
        (relativeSpace R a) fun x => hc.mem_relativeSpace_iff.mp x.2
      norm_map' := fun x => e.norm_map (x : E') }
    fun y => by
      obtain ⟨x, hx⟩ := hc.exists_eq_of_mem_orthogonal y.2.2
      refine ⟨⟨x, hc.mem_relativeSpace_iff.mpr (hx ▸ y.2)⟩, ?_⟩
      ext
      exact hx

omit [FiniteDimensional ℝ E'] in
theorem relativeIsometry_apply (hc : IsLeviCoverComparison e Rs as R a)
    (x : relativeSpace Rs as) : (hc.relativeIsometry x : E) = e x :=
  rfl

/-- `e` intertwines the projections to the relative spaces. -/
theorem starProjection_relativeSpace_map (hc : IsLeviCoverComparison e Rs as R a) (y : E') :
    (relativeSpace R a).starProjection (e y) = e ((relativeSpace Rs as).starProjection y) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hc.mem_relativeSpace_iff.mp
      (Submodule.coe_mem ((relativeSpace Rs as).orthogonalProjectionOnto y))) fun w hw => ?_
  obtain ⟨z, rfl⟩ := hc.exists_eq_of_mem_orthogonal hw.2
  rw [← map_sub, LinearIsometry.inner_map_map]
  exact Submodule.starProjection_inner_eq_zero y z (hc.mem_relativeSpace_iff.mpr hw)

/-- For heights `Hs` on `as` and `H` on `a` whose chambers correspond under `e`, the projected
weights of the negative heights agree. -/
theorem projectedWeight_eq (hc : IsLeviCoverComparison e Rs as R a) (ha : IsLeviSpace R a)
    {Hs : Finset E' → as} {H : Finset E → a}
    (hheight : ∀ x, IsRegular Rs as x → e (Hs (posSet Rs x) : E') = (H (posSet R (e x)) : E)) :
    projectedWeight (relativeSpace R a) (fun P : parabolics R a => ((-H P.val : a) : E)) =
      projectedWeight (relativeSpace Rs as)
        (fun S : parabolics Rs as => ((-Hs S.val : as) : E')) := by
  apply projectedWeight_eq_of_linearIsometryEquiv hc.relativeIsometry
  -- the projected point of a chamber of `as`
  have hpoint (x : E') (hx : IsRegular Rs as x) :
      hc.relativeIsometry ((relativeSpace Rs as).orthogonalProjectionOnto
          ((-Hs (posSet Rs x) : as) : E')) =
        (relativeSpace R a).orthogonalProjectionOnto ((-H (posSet R (e x)) : a) : E) := by
    ext
    rw [relativeIsometry_apply]
    change e ((relativeSpace Rs as).starProjection ((-Hs (posSet Rs x) : as) : E')) =
      (relativeSpace R a).starProjection ((-H (posSet R (e x)) : a) : E)
    rw [← hc.starProjection_relativeSpace_map, Submodule.coe_neg, Submodule.coe_neg, map_neg,
      hheight x hx]
  ext y
  constructor
  · rintro ⟨⟨P, hP⟩, rfl⟩
    obtain ⟨h, hh, rfl⟩ := mem_parabolics_iff.mp hP
    obtain ⟨x, hx, hxh⟩ := hc.exists_isRegular_posSet_eq ha hh
    refine ⟨_, ⟨⟨posSet Rs x, mem_parabolics_iff.mpr ⟨x, hx, rfl⟩⟩, rfl⟩, ?_⟩
    dsimp only
    rw [hpoint x hx, hxh]
  · rintro ⟨_, ⟨⟨S, hS⟩, rfl⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hS
    exact ⟨⟨posSet R (e x), mem_parabolics_iff.mpr ⟨e x, hc.isRegular_map ha hx, rfl⟩⟩,
      (hpoint x hx).symm⟩

/-- **Weights of a Levi subgroup and of its preimage in the simply connected cover.** For a
root set `R` with Levi space `a` and heights `H` whose negatives form a positive orthogonal set,
the twisted weight of `H` equals the twisted weight of heights `Hs` on `as` carried by `e` to
the heights of the corresponding chambers. -/
theorem twistedWeight_eq (hc : IsLeviCoverComparison e Rs as R a) (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {Hs : Finset E' → as} {H : Finset E → a}
    (hH : IsPositiveOrthogonalSet R a (-H))
    (hheight : ∀ x, IsRegular Rs as x → e (Hs (posSet Rs x) : E') = (H (posSet R (e x)) : E)) :
    twistedWeight R a H = twistedWeight Rs as Hs := by
  rw [weightHull R a hR ha H hH, weightHull Rs as (hc.isRootSet hR) (hc.isLeviSpace ha) Hs
    (hc.isPositiveOrthogonalSet ha hH hheight), hc.projectedWeight_eq ha hheight]

end IsLeviCoverComparison

namespace LeviCoverHeightData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M S : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [IsAffine S.X.left] {X : Type v} {Y : Type v'}
  {E' E : Type w'} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {R : Finset E}
  {a : Submodule ℝ E} {HL : TwistedHeightData B U M R a}
  {Bs : TwistedSpace (rationalPoints S) Y} {Us : TwistedUnit Bs}
  {MS : GroupScheme (Spec (CommRingCat.of F))} [IsAffine MS.X.left]
  {Rs : Finset E'} {as : Submodule ℝ E'} (C : LeviCoverHeightData HL Bs Us MS Rs as)

omit [IsAffine M.X.left] in
/-- The Levi height of `m ∈ M_sc(F)` maps under `iso` to the Levi height of `πM(m)`. -/
theorem leviHeight_map (m : rationalPoints MS) :
    C.iso (C.sc.leviHeight m : E') = (HL.leviHeight (rationalPoints.map C.πM m) : E) := by
  rw [TwistedHeightData.leviHeight, TwistedHeightData.leviHeight, C.project]
  rw [show (localHeight MS m).toAdd.comp (characterRestrict C.πM) =
      (localHeight M (rationalPoints.map C.πM m)).toAdd from
    AddMonoidHom.ext fun χ => localHeight_characterRestrict C.πM m χ]

/-- The height of `l ∈ L_sc(F)` at a chamber of `as` maps under `iso` to the height of `π(l)`
at the corresponding chamber of `a`. -/
theorem height_map (ha : IsLeviSpace R a) (l : rationalPoints S) {x : E'}
    (hx : IsRegular Rs as x) :
    C.iso (C.sc.height l (posSet Rs x) : E') =
      (HL.height (rationalPoints.map C.π l) (posSet R (C.iso x)) : E) := by
  have hS : posSet Rs x ∈ parabolics Rs as := mem_parabolics_iff.mpr ⟨x, hx, rfl⟩
  have hP : posSet R (C.iso x) ∈ parabolics R a :=
    mem_parabolics_iff.mpr ⟨C.iso x, C.comparison.isRegular_map ha hx, rfl⟩
  obtain ⟨m, u, hu, k, hk, rfl⟩ := C.sc.factor _ hS l
  rw [C.sc.height_eq hS hu m hk, map_mul, map_mul, C.embed,
    HL.height_eq hP (C.unipotent x hx u hu) _ (C.level k hk), C.leviHeight_map]

end LeviCoverHeightData

/-- **Weights of a Levi subgroup of a simply connected group** (Waldspurger 2009, §4.4, p. 147:
`v^L_R(l) = v^{L_sc}_{R_sc}(l)`). -/
theorem leviCoverWeight : LeviCoverWeightStatement.{u, v, v', w'} := by
  intro F _ _ _ _ G M S MS _ _ _ _ X Y E' E _ _ _ _ _ _ B U R a HL Bs Us Rs as CS hR ha l hpos
  exact CS.comparison.twistedWeight_eq hR ha hpos fun x hx => CS.height_map ha l hx

end Langlands.Endoscopy.Weighted
