import Langlands.AlgebraicGeometry.ProjectiveSpace.CoordinateEvaluation
import Langlands.AlgebraicGeometry.ProjectiveSpace.RationalPointZeros
import Langlands.AlgebraicGeometry.LinearSystem.CoordinateIdentity

/-! # Homogeneous coordinates of rational points of projective space in every degree

For a rational point of `ProjectiveSpace K n` over a field, the normalized coordinates
`pointCoordinates` detect membership of homogeneous polynomials of every degree in the
homogeneous prime of the point, and a chart function `h / X_j ^ d` takes at the point the
value `h (a) / a_j ^ d`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.ProjectiveSpace

universe u

variable {K : Type u} [Field K] (n : ℕ)

attribute [local instance] _root_.AlgebraicGeometry.ProjSpace.algebraAway

/-- The chart evaluation at `a` of the dehomogenization `h / X_j ^ d`. -/
theorem coordinateChartMap_awayMk (a : Fin (n + 1) → K) (j : Fin (n + 1)) (hj : a j ≠ 0)
    (d : ℕ) (h : MvPolynomial (Fin (n + 1)) K)
    (hh : h ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K (d • 1)) :
    coordinateChartMap n a j hj
        (Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
          (_root_.AlgebraicGeometry.ProjSpace.X_mem_one K n j) d h hh) =
      eval a h * (a j)⁻¹ ^ d := by
  change Localization.awayLift (MvPolynomial.eval a) (MvPolynomial.X j)
    (by simpa using (isUnit_iff_ne_zero.mpr hj))
      (Away.mk _ (_root_.AlgebraicGeometry.ProjSpace.X_mem_one K n j) d h hh).val = _
  rw [Away.val_mk]
  exact Localization.awayLift_mk (MvPolynomial.eval a) (MvPolynomial.X j) h ((a j)⁻¹)
    (by simp [hj]) d

/-- The point of the chart `j` evaluating at a vector `a` with `a j ≠ 0` has homogeneous
coordinates `a`. -/
theorem hasCoordinates_chartPoint (a : Fin (n + 1) → K) (j : Fin (n + 1)) (hj : a j ≠ 0) :
    HasCoordinates (chartPoint n j (coordinateChartMap n a j hj) (IsLocalRing.closedPoint K))
      a := by
  set p := chartPoint n j (coordinateChartMap n a j hj) with hp
  intro d h hh
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hC : h = C (h.coeff 0) := by
      rw [← homogeneousComponent_zero, homogeneousComponent_of_mem
        ((mem_homogeneousSubmodule 0 h).mpr hh)]
      simp
    rw [hC, eval_C]
    constructor
    · intro hmem
      by_contra hne
      exact (p (IsLocalRing.closedPoint K)).isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hmem ((IsUnit.mk0 _ hne).map C))
    · intro h0
      rw [h0, map_zero]
      exact zero_mem _
  · refine (mem_asHomogeneousIdeal_iff_not_mem_basicOpen _ h).trans ?_
    have hh' : h ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d :=
      (mem_homogeneousSubmodule d h).mpr hh
    have hchart := Proj.awayι_preimage_basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
      (_root_.AlgebraicGeometry.ProjSpace.X_mem_one K n j) Nat.one_pos hh' hd
    have hpre : p ⁻¹ᵁ Proj.basicOpen (projectiveSpaceGrading K n) h =
        PrimeSpectrum.basicOpen (coordinateChartMap n a j hj
          (Away.isLocalizationElem (_root_.AlgebraicGeometry.ProjSpace.X_mem_one K n j) hh')) :=
      (Scheme.Hom.comp_preimage _ _ _).trans
        ((congrArg (fun U : (Spec (CommRingCat.of
          (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) (MvPolynomial.X j)))).Opens =>
            Spec.map (CommRingCat.ofHom (coordinateChartMap n a j hj).toRingHom) ⁻¹ᵁ U)
            hchart).trans (SpecMap_preimage_basicOpen _ _))
    have hval : coordinateChartMap n a j hj
        (Away.isLocalizationElem (_root_.AlgebraicGeometry.ProjSpace.X_mem_one K n j) hh') =
          eval a h * (a j)⁻¹ ^ d := by
      rw [Away.isLocalizationElem, coordinateChartMap_awayMk, pow_one]
    have hmem := congrArg (fun U : (Spec (CommRingCat.of K)).Opens =>
      IsLocalRing.closedPoint K ∈ U) hpre
    change (p (IsLocalRing.closedPoint K) ∈ Proj.basicOpen (projectiveSpaceGrading K n) h) =
      _ at hmem
    rw [hmem, hval]
    simp only [IsLocalRing.closedPoint, IsLocalRing.maximalIdeal_eq_bot]
    rw [PrimeSpectrum.mem_basicOpen]
    simp [hj]

/-- The normalized coordinates of a rational point are homogeneous coordinates in every
degree. -/
theorem hasCoordinates_pointCoordinates (p : Spec (CommRingCat.of K) ⟶ ProjectiveSpace K n)
    (hp : p ≫ projectiveSpaceToSpec K n = 𝟙 _) :
    HasCoordinates (p (IsLocalRing.closedPoint K)) (pointCoordinates n p hp) := by
  have hj0 : pointCoordinates n p hp (pointChartIndex n p hp) ≠ 0 := by
    rw [pointCoordinates_index]
    exact one_ne_zero
  have h := hasCoordinates_chartPoint n (pointCoordinates n p hp) _ hj0
  rwa [chartPoint_coordinateChartMap] at h

/-- A rational point lies in the coordinate open `D₊(X_j)` exactly when its `j`-th
normalized coordinate is nonzero. -/
theorem mem_coordinateOpen_iff (p : Spec (CommRingCat.of K) ⟶ ProjectiveSpace K n)
    (hp : p ≫ projectiveSpaceToSpec K n = 𝟙 _) (j : Fin (n + 1)) :
    p (IsLocalRing.closedPoint K) ∈ projectiveSpaceCoordinateOpen K n j ↔
      pointCoordinates n p hp j ≠ 0 := by
  rw [mem_projectiveSpaceCoordinateOpen, hasCoordinates_pointCoordinates n p hp 1 _
    (isHomogeneous_X K j), eval_X]

/-- Pulling the section of a Proj basic open `D₊(t)` attached to an element `r` of the
degree-zero localization back along the point `Spec φ ≫ awayι` gives `φ r`. -/
theorem appLE_awayToSection_specMap {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {t : A} {e : ℕ} (ht : t ∈ 𝒜 e)
    (he : 0 < e) {R : CommRingCat.{u}} (φ : CommRingCat.of (Away 𝒜 t) ⟶ R)
    (hle : ⊤ ≤ (Spec.map φ ≫ Proj.awayι 𝒜 t ht he) ⁻¹ᵁ Proj.basicOpen 𝒜 t) (r : Away 𝒜 t) :
    (Scheme.ΓSpecIso R).hom
        ((Spec.map φ ≫ Proj.awayι 𝒜 t ht he).appLE (Proj.basicOpen 𝒜 t) ⊤ hle
          (Proj.awayToSection 𝒜 t r)) = φ r := by
  have hι_top : ⊤ ≤ Proj.awayι 𝒜 t ht he ⁻¹ᵁ Proj.basicOpen 𝒜 t := by
    rw [← Proj.opensRange_awayι 𝒜 t ht he, Scheme.Hom.preimage_opensRange]
  have hsec : (Proj.awayι 𝒜 t ht he).appLE (Proj.basicOpen 𝒜 t) ⊤ hι_top
      (Proj.awayToSection 𝒜 t r) = (Scheme.ΓSpecIso _).inv r := by
    rw [← CommRingCat.comp_apply, LinearSystem.awayι_appLE_awayToSection 𝒜 ht he hι_top]
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map φ) (Proj.awayι 𝒜 t ht he) _ ⊤ ⊤
    hι_top (by simp)]
  simp only [CommRingCat.comp_apply]
  erw [hsec]
  have hat : (Spec.map φ).appLE ⊤ ⊤ (by simp) = (Spec.map φ).appTop := by
    simp [Scheme.Hom.appLE]
  rw [hat]
  have hnat := Scheme.ΓSpecIso_naturality φ
  have := congrArg (fun f => f ((Scheme.ΓSpecIso _).inv r)) hnat
  simp only [CommRingCat.comp_apply, Iso.inv_hom_id_apply] at this
  exact this

/-- Pulling the section of `D₊(X_j)` attached to an element `r` of the chart algebra back
along the point of a chart map `φ` gives `φ r`. -/
theorem chartPoint_appLE_awayToSection (j : Fin (n + 1))
    (φ : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) (MvPolynomial.X j) →ₐ[K] K)
    (hle : ⊤ ≤ chartPoint n j φ ⁻¹ᵁ projectiveSpaceCoordinateOpen K n j)
    (r : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) (MvPolynomial.X j)) :
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom
        ((chartPoint n j φ).appLE (projectiveSpaceCoordinateOpen K n j) ⊤ hle
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
            (MvPolynomial.X j) r)) = φ r :=
  appLE_awayToSection_specMap (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
    (_root_.AlgebraicGeometry.ProjSpace.X_mem_one K n j) Nat.one_pos
    (CommRingCat.ofHom φ.toRingHom) hle r

end Langlands.AlgebraicGeometry.ProjectiveSpace
