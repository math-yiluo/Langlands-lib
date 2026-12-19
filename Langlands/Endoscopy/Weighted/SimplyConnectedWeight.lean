import Langlands.Endoscopy.Weighted.WeightHull
import Langlands.LinearAlgebra.GMFamilyRootGeometry
import Langlands.LinearAlgebra.GMFamilyLeviRootBasis

/-! # Weights of a Levi component and of its simply connected cover

A linear isometry from the space of a root set `Rs` onto the orthogonal complement of the
central space of a root set `R`, carrying `Rs` onto `R` and a Levi space `as` onto the
relative part of a Levi space `a`, identifies the projected hulls of compatible heights and
hence their weights. -/

noncomputable section

open scoped RealInnerProductSpace
open MeasureTheory Langlands.GMFamily

namespace Langlands.Endoscopy.Weighted

universe u

section Transport

variable {E' E : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Projected weights agree when a linear isometry between the projection spaces carries the
projected points of one family onto those of the other. -/
theorem projectedWeight_eq_of_linearIsometryEquiv {V' : Submodule ℝ E'} {V : Submodule ℝ E}
    (e : V' ≃ₗᵢ[ℝ] V) {I J : Type*} [Finite I] [Finite J] {Y' : I → E'} {Y : J → E}
    (h : Set.range (fun j => V.orthogonalProjectionOnto (Y j)) =
      e '' Set.range (fun i => V'.orthogonalProjectionOnto (Y' i))) :
    projectedWeight V Y = projectedWeight V' Y' := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace E' := borel E'
  have _ : BorelSpace E' := ⟨rfl⟩
  change (volume : Measure V).real (convexHull ℝ (Set.range _)) =
    (volume : Measure V').real (convexHull ℝ (Set.range _))
  rw [h]
  have himage : convexHull ℝ (e '' Set.range fun i => V'.orthogonalProjectionOnto (Y' i)) =
      e '' convexHull ℝ (Set.range fun i => V'.orthogonalProjectionOnto (Y' i)) :=
    ((e.toLinearEquiv.toLinearMap).image_convexHull
      (Set.range fun i => V'.orthogonalProjectionOnto (Y' i))).symm
  rw [himage, LinearIsometryEquiv.image_eq_preimage_symm]
  have hK : MeasurableSet (convexHull ℝ (Set.range fun i => V'.orthogonalProjectionOnto (Y' i))) :=
    ((Set.finite_range fun i => V'.orthogonalProjectionOnto (Y' i)).isCompact_convexHull
      ℝ).isClosed.measurableSet
  simp only [Measure.real, (e.symm.measurePreserving).measure_preimage hK.nullMeasurableSet]

end Transport

variable {E' E : Type u} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- `ι` identifies `E'` with the orthogonal complement of the central space of `R`, carries
the root set `Rs` onto `R`, and identifies the Levi space `as` with the preimage of `a`.
For the roots of a Levi component `L` and of the simply connected cover of its derived group,
with compatible quadratic forms, this is the comparison of `𝔞_{R_sc}` with `𝔞_R^L`. -/
structure IsCoverComparison (ι : E' →ₗᵢ[ℝ] E) (Rs : Finset E') (as : Submodule ℝ E')
    (R : Finset E) (a : Submodule ℝ E) : Prop where
  range : LinearMap.range ι.toLinearMap = (centralSpace R)ᗮ
  roots : ι '' (Rs : Set E') = R
  levi : as = a.comap ι.toLinearMap

namespace IsCoverComparison

variable {ι : E' →ₗᵢ[ℝ] E} {Rs : Finset E'} {as : Submodule ℝ E'} {R : Finset E}
  {a : Submodule ℝ E}

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem mem_roots_iff (hc : IsCoverComparison ι Rs as R a) {α : E} :
    α ∈ R ↔ ∃ β ∈ Rs, ι β = α := by
  have h := congrArg (fun s : Set E => α ∈ s) hc.roots
  simp only [Set.mem_image, Finset.mem_coe] at h
  exact (Eq.to_iff h).symm

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem map_mem_roots (hc : IsCoverComparison ι Rs as R a) {β : E'} (hβ : β ∈ Rs) :
    ι β ∈ R :=
  hc.mem_roots_iff.mpr ⟨β, hβ, rfl⟩

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem mem_levi_iff (hc : IsCoverComparison ι Rs as R a) {x : E'} : x ∈ as ↔ ι x ∈ a := by
  rw [hc.levi]; rfl

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem map_mem_orthogonal (hc : IsCoverComparison ι Rs as R a) (x : E') :
    ι x ∈ (centralSpace R)ᗮ := by
  rw [← hc.range]; exact ⟨x, rfl⟩

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem exists_eq_of_mem_orthogonal (hc : IsCoverComparison ι Rs as R a) {y : E}
    (hy : y ∈ (centralSpace R)ᗮ) : ∃ x, ι x = y := by
  rw [← hc.range] at hy; exact hy

omit [FiniteDimensional ℝ E] in
/-- The roots `R` lie in the orthogonal complement of their central space. -/
theorem root_mem_orthogonal {α : E} (hα : α ∈ R) : α ∈ (centralSpace R)ᗮ := by
  intro c hc
  rw [real_inner_comm]
  exact mem_centralSpace_iff.mp hc α hα

/-- In a Levi space, the projection to the orthogonal complement of the central space stays in
the Levi space. -/
theorem starProjection_mem (ha : IsLeviSpace R a) {y : E} (hy : y ∈ a) :
    (centralSpace R)ᗮ.starProjection y ∈ a := by
  have h := Submodule.sub_starProjection_mem_orthogonal (K := (centralSpace R)ᗮ) y
  rw [Submodule.orthogonal_orthogonal] at h
  have h' := a.sub_mem hy (centralSpace_le_of_isLeviSpace ha h)
  rwa [sub_sub_cancel] at h'

/-- On a Levi space, projection to the relative space is projection to the orthogonal
complement of the central space. -/
theorem starProjection_relativeSpace (ha : IsLeviSpace R a) {y : E} (hy : y ∈ a) :
    (relativeSpace R a).starProjection y = (centralSpace R)ᗮ.starProjection y := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨starProjection_mem ha hy, Submodule.coe_mem _⟩ fun w hw => ?_
  exact Submodule.starProjection_inner_eq_zero y w hw.2

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem centralSpace_eq_bot (hc : IsCoverComparison ι Rs as R a) : centralSpace Rs = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  have h1 : ι x ∈ centralSpace R := by
    refine mem_centralSpace_iff.mpr fun α hα => ?_
    obtain ⟨β, hβ, rfl⟩ := hc.mem_roots_iff.mp hα
    rw [LinearIsometry.inner_map_map]
    exact mem_centralSpace_iff.mp hx β hβ
  have h2 := hc.map_mem_orthogonal x
  have h0 : ι x = 0 := by
    have := Submodule.inner_right_of_mem_orthogonal h1 h2
    exact inner_self_eq_zero.mp this
  exact ι.injective (h0.trans (map_zero ι).symm)

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem mem_relativeSpace_iff (hc : IsCoverComparison ι Rs as R a) {x : E'} :
    x ∈ relativeSpace Rs as ↔ x ∈ as := by
  simp [relativeSpace, hc.centralSpace_eq_bot]

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem map_mem_relativeSpace (hc : IsCoverComparison ι Rs as R a) {x : E'} (hx : x ∈ as) :
    ι x ∈ relativeSpace R a :=
  ⟨hc.mem_levi_iff.mp hx, hc.map_mem_orthogonal x⟩

/-- A root restricts to zero on `as` exactly when its image restricts to zero on `a`. -/
theorem restrictedRoot_eq_zero_iff (hc : IsCoverComparison ι Rs as R a) (ha : IsLeviSpace R a)
    (β : E') : restrictedRoot as β = 0 ↔ restrictedRoot a (ι β) = 0 := by
  rw [restrictedRoot_eq_zero_iff_forall_inner, restrictedRoot_eq_zero_iff_forall_inner]
  constructor
  · intro h y hy
    have hβ : ι β ∈ (centralSpace R)ᗮ := hc.map_mem_orthogonal β
    obtain ⟨x, hx⟩ := hc.exists_eq_of_mem_orthogonal
      (Submodule.coe_mem ((centralSpace R)ᗮ.orthogonalProjectionOnto y))
    have hxa : x ∈ as := hc.mem_levi_iff.mpr (by
      rw [hx]; exact starProjection_mem ha hy)
    have hsplit : ⟪ι β, y⟫ = ⟪ι β, (centralSpace R)ᗮ.starProjection y⟫ := by
      have h0 := Submodule.starProjection_inner_eq_zero (K := (centralSpace R)ᗮ) y (ι β) hβ
      rw [inner_sub_left, sub_eq_zero] at h0
      rw [real_inner_comm, h0, real_inner_comm]
    rw [hsplit]
    change ⟪ι β, ((centralSpace R)ᗮ.orthogonalProjectionOnto y : E)⟫ = 0
    rw [← hx, LinearIsometry.inner_map_map]
    exact h x hxa
  · intro h x hx
    rw [← LinearIsometry.inner_map_map ι]
    exact h _ (hc.mem_levi_iff.mp hx)

theorem isRegular_map (hc : IsCoverComparison ι Rs as R a) (ha : IsLeviSpace R a) {x : E'}
    (hx : IsRegular Rs as x) : IsRegular R a (ι x) := by
  refine ⟨hc.mem_levi_iff.mp hx.1, fun α hα hne => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := hc.mem_roots_iff.mp hα
  rw [LinearIsometry.inner_map_map]
  exact hx.2 β hβ fun h0 => hne ((hc.restrictedRoot_eq_zero_iff ha β).mp h0)

/-- Every regular point of `a` has the chamber of a regular point of `as`. -/
theorem exists_isRegular_posSet_eq (hc : IsCoverComparison ι Rs as R a) (ha : IsLeviSpace R a)
    {h : E} (hh : IsRegular R a h) :
    ∃ x, IsRegular Rs as x ∧ posSet R (ι x) = posSet R h := by
  obtain ⟨x, hx⟩ := hc.exists_eq_of_mem_orthogonal
    (Submodule.coe_mem ((centralSpace R)ᗮ.orthogonalProjectionOnto h))
  have hpair (α : E) (hα : α ∈ R) : ⟪α, ι x⟫ = ⟪α, h⟫ := by
    have h0 := Submodule.starProjection_inner_eq_zero (K := (centralSpace R)ᗮ) h α
      (root_mem_orthogonal hα)
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [hx]
    change ⟪α, (centralSpace R)ᗮ.starProjection h⟫ = ⟪α, h⟫
    rw [real_inner_comm, ← h0, real_inner_comm]
  refine ⟨x, ⟨hc.mem_levi_iff.mpr (by rw [hx]; exact starProjection_mem ha hh.1),
    fun β hβ hne => ?_⟩, ?_⟩
  · rw [← LinearIsometry.inner_map_map ι, hpair _ (hc.map_mem_roots hβ)]
    exact hh.2 _ (hc.map_mem_roots hβ) fun h0 => hne ((hc.restrictedRoot_eq_zero_iff ha β).mpr h0)
  · ext α
    simp only [mem_posSet_iff]
    exact and_congr_right fun hα => by rw [hpair α hα]

/-- The isometry of relative spaces induced by `ι`. -/
def relativeIsometry (hc : IsCoverComparison ι Rs as R a) :
    relativeSpace Rs as ≃ₗᵢ[ℝ] relativeSpace R a :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (ι.toLinearMap.comp (relativeSpace Rs as).subtype).codRestrict
        (relativeSpace R a) fun x =>
          hc.map_mem_relativeSpace (x := (x : E')) (hc.mem_relativeSpace_iff.mp x.2)
      norm_map' := fun x => ι.norm_map (x : E') }
    fun y => by
      obtain ⟨x, hx⟩ := hc.exists_eq_of_mem_orthogonal y.2.2
      refine ⟨⟨x, hc.mem_relativeSpace_iff.mpr (hc.mem_levi_iff.mpr (hx ▸ y.2.1))⟩, ?_⟩
      ext
      exact hx

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] in
theorem relativeIsometry_apply (hc : IsCoverComparison ι Rs as R a)
    (x : relativeSpace Rs as) : (hc.relativeIsometry x : E) = ι x :=
  rfl

/-- **Simply connected cover.** For heights `Hs` on `as` and `H` on `a` whose chambers
correspond under `ι` after projection to the orthogonal complement of the central space,
the projected weights of the negative heights agree. -/
theorem projectedWeight_eq (hc : IsCoverComparison ι Rs as R a) (ha : IsLeviSpace R a)
    {Hs : Finset E' → as} {H : Finset E → a}
    (hheight : ∀ x, IsRegular Rs as x →
      ι (Hs (posSet Rs x) : E') = (centralSpace R)ᗮ.starProjection (H (posSet R (ι x)) : E)) :
    projectedWeight (relativeSpace R a) (fun P : parabolics R a => ((-H P.val : a) : E)) =
      projectedWeight (relativeSpace Rs as)
        (fun S : parabolics Rs as => ((-Hs S.val : as) : E')) := by
  apply projectedWeight_eq_of_linearIsometryEquiv hc.relativeIsometry
  -- the projected point of a chamber of `as`
  have hpoint (x : E') (hx : IsRegular Rs as x) :
      hc.relativeIsometry ((relativeSpace Rs as).orthogonalProjectionOnto
          ((-Hs (posSet Rs x) : as) : E')) =
        (relativeSpace R a).orthogonalProjectionOnto ((-H (posSet R (ι x)) : a) : E) := by
    ext
    rw [relativeIsometry_apply]
    have h1 : (((relativeSpace Rs as).orthogonalProjectionOnto
        ((-Hs (posSet Rs x) : as) : E')) : E') = ((-Hs (posSet Rs x) : as) : E') :=
      (Submodule.starProjection_eq_self_iff).mpr
        (hc.mem_relativeSpace_iff.mpr (Submodule.coe_mem _))
    have h2 : (((relativeSpace R a).orthogonalProjectionOnto
        ((-H (posSet R (ι x)) : a) : E)) : E) =
          (centralSpace R)ᗮ.starProjection ((-H (posSet R (ι x)) : a) : E) :=
      starProjection_relativeSpace ha (Submodule.coe_mem _)
    rw [h1, h2, Submodule.coe_neg, Submodule.coe_neg, map_neg, map_neg, hheight x hx]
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
    exact ⟨⟨posSet R (ι x), mem_parabolics_iff.mpr ⟨ι x, hc.isRegular_map ha hx, rfl⟩⟩,
      (hpoint x hx).symm⟩

/-- **Simply connected cover, weights.** Under `WeightHullStatement`, the twisted weight of
the heights on `a` equals the twisted weight of the corresponding heights on `as`. -/
theorem twistedWeight_eq (hW : WeightHullStatement.{u}) (hc : IsCoverComparison ι Rs as R a)
    (hRs : IsRootSet Rs) (has : IsLeviSpace Rs as) (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Hs : Finset E' → as} {H : Finset E → a}
    (hHs : IsPositiveOrthogonalSet Rs as (-Hs)) (hH : IsPositiveOrthogonalSet R a (-H))
    (hheight : ∀ x, IsRegular Rs as x →
      ι (Hs (posSet Rs x) : E') = (centralSpace R)ᗮ.starProjection (H (posSet R (ι x)) : E)) :
    twistedWeight R a H = twistedWeight Rs as Hs := by
  rw [hW R a hR ha H hH, hW Rs as hRs has Hs hHs, hc.projectedWeight_eq ha hheight]

end IsCoverComparison

end Langlands.Endoscopy.Weighted
