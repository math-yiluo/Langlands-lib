import Langlands.Geometry.Building.KPOptimalPointExistenceStatement
import Langlands.Geometry.Building.KPRationalRootFrame
import Langlands.Geometry.Building.AffineChamberSimpleCone
import Langlands.Geometry.Building.AffineFacetCompactness
import Langlands.Geometry.Building.AffineFacetTransport
import Langlands.Geometry.Building.AffineRootSystemTransport
import Langlands.Analysis.RationalPolyhedronMaxMin

/-!
# Existence of rational optimal points (KP §13.4)

For an affine root system with a positive rational period, a regular point `c` and a nonempty
finite subset `S` of the strip `Σ` of the chamber of `c`, the minimum of the roots of `S`
attains its maximum on the closed chamber at a rational point
(`IsAffineRootSystemWithRankZero.exists_isOptimalPointFor`). This proves
`OptimalPointExistenceStatement` (`optimalPointExistence`), following the linear-programming
argument after Kaletha–Prasad, Definition 13.4.2.

In the coordinates of `IsAffineRootSystemWithRankZero.rationalRootFrame`, every root is an
affine function with rational coefficients. The closed chamber is the rational polyhedron cut
out by its finitely many simple affine roots, and it is compact. The max–min problem is then
solved by `exists_ratCast_maxMin_rationalPolyhedron`, and rational coordinates give a rational
point.
-/

noncomputable section

universe u v

namespace Langlands.Geometry.Building.AffineRootSystem

open GalleryGeometry

variable {V : Type u} {A : Type v} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  {Ψ : Set (A →ᵃ[ℝ] ℝ)}

/-- In the coordinates of a rational root frame, the points where finitely many roots are
nonnegative form a rational polyhedron: the row of a root `ψ` is `-ψ ≤ 0`, that is
`-∑ i, a_i y_i ≤ a_0` for the frame coefficients `a_i` and constant `a_0` of `ψ`. -/
theorem RationalRootFrame.mem_rationalPolyhedron_iff_forall_nonneg (R : RationalRootFrame Ψ)
    {T : Finset (A →ᵃ[ℝ] ℝ)} (hT : ∀ ψ ∈ T, ψ ∈ Ψ) (y : Fin (Module.finrank ℝ V) → ℝ) :
    y ∈ rationalPolyhedron (Matrix.of fun (ψ : T) i => -R.rootCoefficient ⟨ψ.1, hT ψ.1 ψ.2⟩ i)
        (fun ψ => R.rootConstant ⟨ψ.1, hT ψ.1 ψ.2⟩) ↔
      ∀ ψ ∈ T, 0 ≤ ψ (R.fromCoordinates y) := by
  rw [mem_rationalPolyhedron_iff]
  constructor
  · intro h ψ hψ
    have h' := h ⟨ψ, hψ⟩
    rw [R.apply_fromCoordinates ⟨ψ, hT ψ hψ⟩]
    simp only [Matrix.of_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib] at h'
    linarith
  · intro h ψ
    have h' := h ψ.1 ψ.2
    rw [R.apply_fromCoordinates ⟨ψ.1, hT ψ.1 ψ.2⟩] at h'
    simp only [Matrix.of_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
    linarith

/-- **Existence of rational optimal points** (KP §13.4, after Definition 13.4.2). For an
affine root system with a positive rational period, a regular point `c` and a nonempty finite
subset `S` of `Σ`, some rational point of the closed chamber maximizes `min_{ψ ∈ S} ψ` there. -/
theorem IsAffineRootSystemWithRankZero.exists_isOptimalPointFor
    (hΨ : IsAffineRootSystemWithRankZero Ψ) {r : ℝ} (hr : r ∈ rationalRootPeriods Ψ)
    {c : A} (hc : IsRegular Ψ c) {S : Finset (A →ᵃ[ℝ] ℝ)} (hS : S.Nonempty)
    (hSsub : (↑S : Set (A →ᵃ[ℝ] ℝ)) ⊆ positiveRootsBelowPeriod Ψ c) :
    ∃ x : A, IsOptimalPointFor Ψ c S x := by
  classical
  let R := hΨ.rationalRootFrame hr
  have hSΨ : ∀ ψ ∈ S, ψ ∈ Ψ := fun ψ hψ => positiveRootsBelowPeriod_subset c (hSsub hψ)
  -- the closed chamber in coordinates
  let T : Finset (A →ᵃ[ℝ] ℝ) := (finite_simpleAffineRoots hΨ hc).toFinset
  have hTΨ : ∀ ψ ∈ T, ψ ∈ Ψ := fun ψ hψ =>
    simpleAffineRoots_subset _ _ ((finite_simpleAffineRoots hΨ hc).mem_toFinset.1 hψ)
  set P := rationalPolyhedron (Matrix.of fun (ψ : T) i => -R.rootCoefficient ⟨ψ.1, hTΨ ψ.1 ψ.2⟩ i)
    (fun ψ => R.rootConstant ⟨ψ.1, hTΨ ψ.1 ψ.2⟩) with hPdef
  have hP : ∀ y, y ∈ P ↔ R.fromCoordinates y ∈ facetClosure Ψ c := by
    intro y
    rw [hPdef, R.mem_rationalPolyhedron_iff_forall_nonneg hTΨ,
      mem_facetClosure_iff_simple_nonneg hΨ hc]
    exact forall_congr' fun ψ => imp_congr_left (finite_simpleAffineRoots hΨ hc).mem_toFinset
  let e : A ≃ᵃ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := R.fromCoordinates.symm
  have hPe : P = e '' facetClosure Ψ c := by
    ext y
    rw [hP]
    constructor
    · intro hy
      exact ⟨R.fromCoordinates y, hy, R.fromCoordinates.symm_apply_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [R.fromCoordinates.apply_symm_apply]
  have hcompact : IsCompact P := by
    rw [hPe, image_facetClosure_transportedRoots e Ψ c]
    exact (hΨ.transport e).isCompact_facetClosure (e c)
  have hne : P.Nonempty := ⟨e c, (hP _).2 (by
    rw [R.fromCoordinates.apply_symm_apply]
    exact mem_facetClosure_self Ψ c)⟩
  have : Nonempty S := hS.coe_sort
  obtain ⟨q, hqP, hq⟩ := exists_ratCast_maxMin_rationalPolyhedron hcompact hne
    (fun (ψ : S) i => R.rootCoefficient ⟨ψ.1, hSΨ ψ.1 ψ.2⟩ i)
    (fun (ψ : S) => R.rootConstant ⟨ψ.1, hSΨ ψ.1 ψ.2⟩)
  refine ⟨R.fromCoordinates fun i => (q i : ℝ), isOptimalPointFor_iff.2
    ⟨hc, hS, hSsub, (hP _).1 hqP, fun y hy => ?_, R.isRationalPoint_fromCoordinates q⟩⟩
  have hey : e y ∈ P := (hP _).2 (by rwa [R.fromCoordinates.apply_symm_apply])
  obtain ⟨k, hk⟩ := hq (e y) hey
  refine ⟨k.1, k.2, fun ψ hψ => ?_⟩
  have h := hk ⟨ψ, hψ⟩
  have hy' : k.1 y = k.1 (R.fromCoordinates (e y)) := by
    rw [R.fromCoordinates.apply_symm_apply]
  rw [hy', R.apply_fromCoordinates ⟨k.1, hSΨ k.1 k.2⟩,
    R.apply_fromCoordinates ⟨ψ, hSΨ ψ hψ⟩]
  exact h

/-- The proposition `OptimalPointExistenceStatement` holds. -/
theorem optimalPointExistence : OptimalPointExistenceStatement.{u, v} := by
  intro V A _ _ _ Ψ hΨ hper c hc S hS hSsub
  obtain ⟨r, hr⟩ := hper
  exact hΨ.exists_isOptimalPointFor hr hc hS hSsub

end Langlands.Geometry.Building.AffineRootSystem
