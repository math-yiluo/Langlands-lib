import Langlands.Endoscopy.Weighted.SimplyConnectedWeight

/-! # Root data of a simply connected cover from the root data of the Levi component

Under a cover comparison `IsCoverComparison ι Rs as R a`, the root set, Levi space and
positivity conditions on the side of `Rs` follow from those on the side of `R`. So the
equality of twisted weights needs hypotheses on the side of `R` only. -/

noncomputable section

open scoped RealInnerProductSpace
open Classical Langlands.GMFamily

namespace Langlands.Endoscopy.Weighted

universe u

/-- Pairing with a vector of a subspace does not see the projection to that subspace. -/
private theorem inner_starProjection_of_mem {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {K : Submodule ℝ F} [K.HasOrthogonalProjection] {w : F}
    (hw : w ∈ K) (y : F) : ⟪w, K.starProjection y⟫ = ⟪w, y⟫ := by
  have h0 := Submodule.starProjection_inner_eq_zero (K := K) y w hw
  rw [inner_sub_left, sub_eq_zero] at h0
  rw [real_inner_comm, ← h0, real_inner_comm]

variable {E' E : Type u} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace IsCoverComparison

variable {ι : E' →ₗᵢ[ℝ] E} {Rs : Finset E'} {as : Submodule ℝ E'} {R : Finset E}
  {a : Submodule ℝ E}

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
/-- `Rs` is a root set when `R` is. -/
theorem isRootSet (hc : IsCoverComparison ι Rs as R a) (hR : IsRootSet R) : IsRootSet Rs := by
  refine ⟨fun h0 => hR.1 (by simpa using hc.map_mem_roots h0), fun α hα β hβ => ?_,
    fun α hα β hβ => ?_⟩
  · obtain ⟨γ, hγ, hγe⟩ := hc.mem_roots_iff.mp
      (hR.2.1 _ (hc.map_mem_roots hα) _ (hc.map_mem_roots hβ))
    have he : γ = β - (2 * ⟪β, α⟫ / ⟪α, α⟫) • α := by
      apply ι.injective
      rw [hγe, map_sub, map_smul, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map]
    exact he ▸ hγ
  · simpa only [LinearIsometry.inner_map_map] using
      hR.2.2 _ (hc.map_mem_roots hα) _ (hc.map_mem_roots hβ)

omit [FiniteDimensional ℝ E'] in
/-- A root of `R` pairs with a point as with its projection to the orthogonal complement of
the central space. -/
theorem inner_root_starProjection {α : E} (hα : α ∈ R) (y : E) :
    ⟪α, (centralSpace R)ᗮ.starProjection y⟫ = ⟪α, y⟫ :=
  inner_starProjection_of_mem (root_mem_orthogonal hα) y

omit [FiniteDimensional ℝ E'] in
/-- `as` is a Levi space for `Rs` when `a` is one for `R`. -/
theorem isLeviSpace (hc : IsCoverComparison ι Rs as R a) (ha : IsLeviSpace R a) :
    IsLeviSpace Rs as := by
  obtain ⟨h₀, rfl⟩ := ha
  obtain ⟨x₀, hx₀⟩ := hc.exists_eq_of_mem_orthogonal
    (Submodule.coe_mem ((centralSpace R)ᗮ.orthogonalProjectionOnto h₀))
  have hpair (β : E') (hβ : β ∈ Rs) : ⟪ι β, h₀⟫ = ⟪β, x₀⟫ := by
    rw [← LinearIsometry.inner_map_map ι β x₀, hx₀]
    exact (inner_root_starProjection (hc.map_mem_roots hβ) h₀).symm
  refine ⟨x₀, ?_⟩
  ext y
  rw [hc.mem_levi_iff, mem_leviSpaceOf_iff, mem_leviSpaceOf_iff]
  constructor
  · intro h β hβ h0
    rw [← LinearIsometry.inner_map_map ι]
    exact h _ (hc.map_mem_roots hβ) ((hpair β hβ).trans h0)
  · intro h α hα h0
    obtain ⟨β, hβ, rfl⟩ := hc.mem_roots_iff.mp hα
    rw [LinearIsometry.inner_map_map]
    exact h β hβ ((hpair β hβ).symm.trans h0)

/-- The inclusion of `as` into `a` induced by `ι`. -/
def leviMap (hc : IsCoverComparison ι Rs as R a) : as →ₗ[ℝ] a :=
  (ι.toLinearMap.comp as.subtype).codRestrict a fun x =>
    (hc.mem_levi_iff (x := (x : E'))).mp x.2

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem leviMap_apply (hc : IsCoverComparison ι Rs as R a) (x : as) :
    (hc.leviMap x : E) = ι x :=
  rfl

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem leviMap_injective (hc : IsCoverComparison ι Rs as R a) :
    Function.Injective hc.leviMap := fun _ _ h =>
  Subtype.ext (ι.injective (congrArg Subtype.val h))

/-- Restriction of roots commutes with `ι`: the restriction to `a` of `ι β` is the image of
the restriction to `as` of `β`. -/
theorem restrictedRoot_map (hc : IsCoverComparison ι Rs as R a) (ha : IsLeviSpace R a)
    (β : E') : restrictedRoot a (ι β) = hc.leviMap (restrictedRoot as β) := by
  apply Subtype.ext
  rw [leviMap_apply]
  change a.starProjection (ι β) = ι (as.starProjection β)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hc.mem_levi_iff.mp (Submodule.coe_mem (as.orthogonalProjectionOnto β))) fun w hw => ?_
  obtain ⟨z, hz⟩ := hc.exists_eq_of_mem_orthogonal
    (Submodule.coe_mem ((centralSpace R)ᗮ.orthogonalProjectionOnto w))
  have hza : z ∈ as := hc.mem_levi_iff.mpr (by rw [hz]; exact starProjection_mem ha hw)
  rw [← map_sub, ← inner_starProjection_of_mem
    (hc.map_mem_orthogonal (β - as.starProjection β)) w]
  change ⟪ι (β - as.starProjection β), ((centralSpace R)ᗮ.orthogonalProjectionOnto w : E)⟫ = 0
  rw [← hz, LinearIsometry.inner_map_map]
  exact Submodule.starProjection_inner_eq_zero β z hza

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem map_mem_posSet_iff (hc : IsCoverComparison ι Rs as R a) {β x : E'} :
    ι β ∈ posSet R (ι x) ↔ β ∈ posSet Rs x := by
  rw [mem_posSet_iff, mem_posSet_iff, LinearIsometry.inner_map_map]
  refine and_congr_left fun _ => ⟨fun h => ?_, hc.map_mem_roots⟩
  obtain ⟨γ, hγ, he⟩ := hc.mem_roots_iff.mp h
  exact ι.injective he ▸ hγ

theorem map_mem_restrictedRoots_iff (hc : IsCoverComparison ι Rs as R a)
    (ha : IsLeviSpace R a) {x : E'} {v : as} :
    hc.leviMap v ∈ restrictedRoots a (posSet R (ι x)) ↔ v ∈ restrictedRoots as (posSet Rs x) := by
  simp only [restrictedRoots, Finset.mem_image]
  constructor
  · rintro ⟨α, hα, he⟩
    obtain ⟨β, hβ, rfl⟩ := hc.mem_roots_iff.mp (Finset.mem_filter.mp hα).1
    rw [hc.restrictedRoot_map ha] at he
    exact ⟨β, hc.map_mem_posSet_iff.mp hα, hc.leviMap_injective he⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨ι β, hc.map_mem_posSet_iff.mpr hβ, hc.restrictedRoot_map ha β⟩

theorem exists_eq_of_mem_restrictedRoots (hc : IsCoverComparison ι Rs as R a)
    (ha : IsLeviSpace R a) {x : E'} {w : a} (hw : w ∈ restrictedRoots a (posSet R (ι x))) :
    ∃ v, hc.leviMap v = w := by
  simp only [restrictedRoots, Finset.mem_image] at hw
  obtain ⟨α, hα, rfl⟩ := hw
  obtain ⟨β, -, rfl⟩ := hc.mem_roots_iff.mp (Finset.mem_filter.mp hα).1
  exact ⟨restrictedRoot as β, (hc.restrictedRoot_map ha β).symm⟩

theorem map_mem_simpleRoots_iff (hc : IsCoverComparison ι Rs as R a)
    (ha : IsLeviSpace R a) {x : E'} {v : as} :
    hc.leviMap v ∈ simpleRoots a (posSet R (ι x)) ↔ v ∈ simpleRoots as (posSet Rs x) := by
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

/-- `ι` carries adjacent chambers of `as` to adjacent chambers of `a`. -/
theorem isAdjacentAlong_map (hc : IsCoverComparison ι Rs as R a) (ha : IsLeviSpace R a)
    {x x' : E'} {v : as} (h : IsAdjacentAlong Rs as (posSet Rs x) (posSet Rs x') v) :
    IsAdjacentAlong R a (posSet R (ι x)) (posSet R (ι x')) (hc.leviMap v) := by
  refine ⟨(hc.map_mem_simpleRoots_iff ha).mpr h.1, ?_, fun α hα hne => ?_⟩
  · rw [← map_neg]
    exact (hc.map_mem_simpleRoots_iff ha).mpr h.2.1
  · obtain ⟨β, hβ, rfl⟩ := hc.mem_roots_iff.mp hα
    rw [hc.map_mem_posSet_iff, hc.map_mem_posSet_iff]
    refine h.2.2 β hβ fun t ht => hne t ?_
    rw [hc.restrictedRoot_map ha, ht, map_smul]

/-- Positivity of the negative heights transfers from `a` to `as`. -/
theorem isPositiveOrthogonalSet (hc : IsCoverComparison ι Rs as R a) (ha : IsLeviSpace R a)
    {Hs : Finset E' → as} {H : Finset E → a} (hH : IsPositiveOrthogonalSet R a (-H))
    (hheight : ∀ x, IsRegular Rs as x →
      ι (Hs (posSet Rs x) : E') = (centralSpace R)ᗮ.starProjection (H (posSet R (ι x)) : E)) :
    IsPositiveOrthogonalSet Rs as (-Hs) := by
  intro S hS S' hS' v hv
  obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hS
  obtain ⟨x', hx', rfl⟩ := mem_parabolics_iff.mp hS'
  obtain ⟨r, hr, he⟩ := hH _ (mem_parabolics_iff.mpr ⟨ι x, hc.isRegular_map ha hx, rfl⟩) _
    (mem_parabolics_iff.mpr ⟨ι x', hc.isRegular_map ha hx', rfl⟩) _ (hc.isAdjacentAlong_map ha hv)
  refine ⟨r, hr, Subtype.ext (ι.injective ?_)⟩
  have he' := congrArg (fun y : a => (centralSpace R)ᗮ.starProjection (y : E)) he
  simp only [Pi.neg_apply, Submodule.coe_sub, Submodule.coe_neg, Submodule.coe_smul, map_sub,
    map_neg, map_smul] at he' ⊢
  rw [hheight x hx, hheight x' hx', he', leviMap_apply,
    Submodule.starProjection_eq_self_iff.mpr (hc.map_mem_orthogonal _)]

/-- **Simply connected cover, weights, from the side of `R`.** Under `WeightHullStatement`,
for a root set `R` with Levi space `a` and heights `H` whose negatives form a positive
orthogonal set, the twisted weight of `H` equals the twisted weight of compatible heights
`Hs` for the cover. -/
theorem twistedWeight_eq' (hW : WeightHullStatement.{u}) (hc : IsCoverComparison ι Rs as R a)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) {Hs : Finset E' → as} {H : Finset E → a}
    (hH : IsPositiveOrthogonalSet R a (-H))
    (hheight : ∀ x, IsRegular Rs as x →
      ι (Hs (posSet Rs x) : E') = (centralSpace R)ᗮ.starProjection (H (posSet R (ι x)) : E)) :
    twistedWeight R a H = twistedWeight Rs as Hs :=
  hc.twistedWeight_eq hW (hc.isRootSet hR) (hc.isLeviSpace ha) hR ha
    (hc.isPositiveOrthogonalSet ha hH hheight) hH hheight

end IsCoverComparison

end Langlands.Endoscopy.Weighted
