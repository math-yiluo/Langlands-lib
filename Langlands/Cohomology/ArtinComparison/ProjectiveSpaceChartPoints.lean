import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceChartMaps
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceModuleDirectImageComparison
import Langlands.Cohomology.ArtinComparison.EtaleCoordinateValues
import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSections

/-! # Complex points of relative projective space in the standard charts -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Filter Topology
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison.TwistFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

section Values

/-- The morphism `Spec ℂ ⟶ Z` underlying a complex point. -/
abbrev pointLeft {Z : Over (Spec (.of ℂ))} (x : complexPoints Z) : Spec (.of ℂ) ⟶ Z.left :=
  CommaMorphism.left (show ringTest ℂ ℂ ⟶ Z from x)

theorem rationalPointEquiv_symm_left' {Z : Over (Spec (.of ℂ))} (x : complexPoints Z) :
    ((rationalPointEquiv ℂ Z).symm x).left = pointLeft x :=
  rationalPointEquiv_symm_left ℂ Z x

theorem top_le_preimage_of_mem {Z : Over (Spec (.of ℂ))} {U : Z.left.Opens}
    {x : complexPoints Z} (hx : x ∈ complexZariskiOpen Z U) : ⊤ ≤ pointLeft x ⁻¹ᵁ U := by
  have h : pointLeft x (IsLocalRing.closedPoint ℂ) ∈ U := by
    rw [← rationalPointEquiv_symm_left']
    exact hx
  exact (Scheme.preimage_eq_top_of_closedPoint_mem _ h).ge

/-- The value at a complex point of a section over an open containing the point is the pullback
of the section to `Spec ℂ`. -/
theorem complexLocalValue_eq_appLE {Z : Over (Spec (.of ℂ))} {U : Z.left.Opens}
    (a : Γ(Z.left, U)) (x : complexPoints Z) (h : ⊤ ≤ pointLeft x ⁻¹ᵁ U) :
    complexLocalValue Z U a x =
      (Scheme.ΓSpecIso (.of ℂ)).hom ((pointLeft x).appLE U ⊤ h a) := by
  have hx : ((rationalPointEquiv ℂ Z).symm x).left (IsLocalRing.closedPoint ℂ) ∈ U := by
    rw [rationalPointEquiv_symm_left']
    exact h trivial
  unfold complexLocalValue
  rw [Langlands.AlgebraicGeometry.PointManifold.localValue_of_mem a hx,
    Langlands.AlgebraicGeometry.PointManifold.pointEval_germ_eq_appLE,
    appLE_congr (rationalPointEquiv_symm_left' x)]
  rfl

end Values

section Scaling

variable {n : ℕ} {B : Type} [CommRing B]

theorem chartEval_eq_of_ratio (i : Fin (n + 1)) {ψ φ : ChartRing n i →+* B}
    (h : ∀ l, ψ (ProjSpace.ratio (ULift.{0} ℤ) n i l) = φ (ProjSpace.ratio (ULift.{0} ℤ) n i l)) :
    ψ = φ := by
  rw [eq_chartEval i ψ, eq_chartEval i φ]
  simp only [h]

/-- Chart evaluation only depends on the homogeneous coordinates up to a common unit. -/
theorem chartEval_smul (i : Fin (n + 1)) (w : Fin (n + 1) → B) (c : B) (hw : IsUnit (w i))
    (hcw : IsUnit ((c • w) i)) : chartEval i (c • w) hcw = chartEval i w hw := by
  apply chartEval_eq_of_ratio
  intro l
  apply hcw.mul_left_injective
  change chartEval i (c • w) hcw _ * (c • w) i = chartEval i w hw _ * (c • w) i
  rw [chartEval_ratio, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm,
    chartEval_ratio]

theorem chartEval_congr (i : Fin (n + 1)) {w w' : Fin (n + 1) → B} (h : w = w')
    (hw : IsUnit (w i)) (hw' : IsUnit (w' i)) : chartEval i w hw = chartEval i w' hw' := by
  subst h
  rfl

end Scaling

variable {n : ℕ} (Y : Over (Spec (.of ℂ)))

/-- The projection of `ℙⁿ_Y` to the integral model of projective space. -/
abbrev toIntegral : (complexProjectiveSpace n Y).left ⟶ projectiveSpaceAtUniverse.{0} n :=
  projectiveSpaceOver.toIntegralAtUniverse n Y.left

/-- The standard open `D₊(X i)` of `ℙⁿ_Y`. -/
abbrev chartOpenOver (i : Fin (n + 1)) : (complexProjectiveSpace n Y).left.Opens :=
  toIntegral Y ⁻¹ᵁ chartOpen n i

/-- The embedding of the complex numbers into the global functions of `Spec ℂ`. -/
abbrev scalarsToΓ : ℂ →+* Γ(Spec (.of ℂ), ⊤) := (Scheme.ΓSpecIso (.of ℂ)).inv.hom

/-- The complex point of `ℙⁿ_Y` over `y` with homogeneous coordinates `w`, read in the chart of
`X i`. -/
def chartPoint (i : Fin (n + 1)) (y : complexPoints Y) (w : Fin (n + 1) → ℂ) (hw : w i ≠ 0) :
    complexPoints (complexProjectiveSpace n Y) :=
  Over.homMk (U := ringTest ℂ ℂ) (V := complexProjectiveSpace n Y)
    (chartMap i (pointLeft y) (scalarsToΓ.comp (chartEval i w (Ne.isUnit hw)))) (by
      change chartMap _ _ _ ≫ pullback.fst _ _ ≫ Y.hom = _
      rw [chartMap_fst_assoc]
      exact Over.w (show ringTest ℂ ℂ ⟶ Y from y))

theorem pointLeft_chartPoint (i : Fin (n + 1)) (y : complexPoints Y) (w : Fin (n + 1) → ℂ)
    (hw : w i ≠ 0) :
    pointLeft (chartPoint Y i y w hw) =
      chartMap i (pointLeft y) (scalarsToΓ.comp (chartEval i w (Ne.isUnit hw))) :=
  rfl

theorem top_le_preimage_chartOpenOver (i : Fin (n + 1)) (y : complexPoints Y)
    (w : Fin (n + 1) → ℂ) (hw : w i ≠ 0) :
    ⊤ ≤ pointLeft (chartPoint Y i y w hw) ⁻¹ᵁ chartOpenOver Y i := by
  rw [pointLeft_chartPoint]
  exact (chartMap_preimage i _ _).ge

theorem chartPoint_mem (i : Fin (n + 1)) (y : complexPoints Y) (w : Fin (n + 1) → ℂ)
    (hw : w i ≠ 0) : chartPoint Y i y w hw ∈ complexZariskiOpen _ (chartOpenOver Y i) := by
  change ((rationalPointEquiv ℂ _).symm (chartPoint Y i y w hw)).left
    (IsLocalRing.closedPoint ℂ) ∈ chartOpenOver Y i
  rw [rationalPointEquiv_symm_left']
  exact top_le_preimage_chartOpenOver Y i y w hw trivial

/-- The value of a chart function at a chart point is the chart evaluation of the homogeneous
coordinates. -/
theorem complexLocalValue_chartPoint (i : Fin (n + 1)) (y : complexPoints Y)
    (w : Fin (n + 1) → ℂ) (hw : w i ≠ 0) (r : ChartRing n i) :
    complexLocalValue _ (chartOpenOver Y i)
        ((toIntegral Y).app (chartOpen n i) (Proj.awayToSection (𝒜 n) (MvPolynomial.X i) r))
        (chartPoint Y i y w hw) = chartEval i w (Ne.isUnit hw) r := by
  rw [complexLocalValue_eq_appLE _ _ (top_le_preimage_chartOpenOver Y i y w hw)]
  have h := chartMap_appLE i (pointLeft y) (scalarsToΓ.comp (chartEval i w (Ne.isUnit hw))) r
    (chartMap_preimage i _ _).ge
  refine (congrArg (Scheme.ΓSpecIso (.of ℂ)).hom.hom h).trans ?_
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of ℂ)) _

/-- A chart point does not depend on the chart used to read it. -/
theorem chartPoint_eq (i j : Fin (n + 1)) (y : complexPoints Y) (w : Fin (n + 1) → ℂ)
    (hi : w i ≠ 0) (hj : w j ≠ 0) : chartPoint Y i y w hi = chartPoint Y j y w hj := by
  apply Over.OverMorphism.ext
  change chartMap i _ _ = chartMap j _ _
  rw [chartEval_comp, chartEval_comp]
  exact chartMap_chartEval_eq _ _ i j _ _

/-- A chart point only depends on the homogeneous coordinates up to a nonzero scalar. -/
theorem chartPoint_smul (i : Fin (n + 1)) (y : complexPoints Y) (w : Fin (n + 1) → ℂ)
    (hw : w i ≠ 0) (c : ℂ) (hcw : (c • w) i ≠ 0) :
    chartPoint Y i y (c • w) hcw = chartPoint Y i y w hw := by
  apply Over.OverMorphism.ext
  change chartMap i _ _ = chartMap i _ _
  rw [chartEval_smul i w c (Ne.isUnit hw)]

theorem chartPoint_congr (i : Fin (n + 1)) (y : complexPoints Y) {w w' : Fin (n + 1) → ℂ}
    (h : w = w') (hw : w i ≠ 0) (hw' : w' i ≠ 0) :
    chartPoint Y i y w hw = chartPoint Y i y w' hw' := by
  subst h
  rfl

/-- A chart point lies over its base point. -/
theorem chartPoint_proj (i : Fin (n + 1)) (y : complexPoints Y) (w : Fin (n + 1) → ℂ)
    (hw : w i ≠ 0) :
    (schemePointTopCatFunctor ℂ ℂ).map (complexProjectiveSpaceProjection n Y)
      (chartPoint Y i y w hw) = y := by
  apply Over.OverMorphism.ext
  change chartMap _ _ _ ≫ pullback.fst _ _ = pointLeft y
  exact chartMap_fst _ _ _

/-- The chart point over `y` with affine coordinates `z` in the chart of `X i`. -/
abbrev fibrePoint (i : Fin (n + 1)) (y : complexPoints Y) (z : Fin n → ℂ) :
    complexPoints (complexProjectiveSpace n Y) :=
  chartPoint Y i y (Fin.insertNth i 1 z) (by simp)

/-- Every complex point in the chart of `X i` is a chart point over its image in `Y`. -/
theorem exists_eq_fibrePoint (i : Fin (n + 1)) (x : complexPoints (complexProjectiveSpace n Y))
    (hx : x ∈ complexZariskiOpen _ (chartOpenOver Y i)) :
    ∃ z : Fin n → ℂ, x = fibrePoint Y i
      ((schemePointTopCatFunctor ℂ ℂ).map (complexProjectiveSpaceProjection n Y) x) z := by
  obtain ⟨ψ, hψ⟩ := exists_eq_chartMap i (pointLeft x) (top_le_preimage_of_mem hx)
  let ψ' : ChartRing n i →+* ℂ := (Scheme.ΓSpecIso (.of ℂ)).hom.hom.comp ψ
  have h1 : ψ = scalarsToΓ.comp ψ' := by
    ext r
    exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of ℂ)) (ψ r)).symm
  have h2 := eq_chartEval i ψ'
  let v : Fin (n + 1) → ℂ := fun l ↦ ψ' (ProjSpace.ratio (ULift.{0} ℤ) n i l)
  have hvi : v i = 1 := by
    simp only [v, ProjSpace.ratio_self, map_one]
  refine ⟨fun j ↦ v (i.succAbove j), ?_⟩
  have hv : v = Fin.insertNth i 1 (fun j ↦ v (i.succAbove j)) := by
    funext l
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j, rfl⟩
    · rw [Fin.insertNth_apply_same, hvi]
    · rw [Fin.insertNth_apply_succAbove]
  apply Over.OverMorphism.ext
  change pointLeft x = chartMap i (pointLeft x ≫ pullback.fst _ _) _
  refine hψ.trans ?_
  congr 1
  rw [h1]
  congr 1
  exact h2.trans (chartEval_congr i hv _ _)

section Fibre

open Langlands.AlgebraicGeometry.PointManifold (sectionsCoordEquiv)

/-- The affine space `Spec ℂ[z₁, …, z_m]`, as a complex scheme. -/
abbrev PolyTest (m : ℕ) : Over (Spec (.of ℂ)) := ringTest ℂ (MvPolynomial (Fin m) ℂ)

/-- The coordinate function `z j` on `Spec ℂ[z₁, …, z_m]`. -/
abbrev polyCoord (m : ℕ) (j : Fin m) : Γ((PolyTest m).left, ⊤) :=
  (Scheme.ΓSpecIso (.of (MvPolynomial (Fin m) ℂ))).inv (MvPolynomial.X j)

theorem appTop_polynomialPointEquiv (m : ℕ) (z : Fin m → ℂ) (p : MvPolynomial (Fin m) ℂ) :
    (pointLeft (polynomialPointEquiv m z)).appTop
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin m) ℂ))).inv p) =
      scalarsToΓ (MvPolynomial.aeval z p) := by
  have h1 := regularEvaluation_polynomialPointEquiv m z p
  have h2 := RingHom.congr_fun
    (Langlands.AlgebraicGeometry.PointManifold.Analytic.regularEvaluation_eq_pullback
      (polynomialPointEquiv m z))
    ((spectrumCoordinateAlgEquiv ℂ (MvPolynomial (Fin m) ℂ)).symm p)
  rw [← h1]
  change _ = scalarsToΓ
    ((Langlands.AlgebraicGeometry.PointManifold.Analytic.regularEvaluation
      (polynomialPointEquiv m z)).toRingHom _)
  rw [h2]
  exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of ℂ)) _).symm

theorem complexLocalValue_top_polyCoord (m : ℕ) (z : Fin m → ℂ) (j : Fin m) :
    complexLocalValue (PolyTest m) ⊤ (polyCoord m j) (polynomialPointEquiv m z) = z j := by
  rw [complexLocalValue_eq_appLE _ _ (Scheme.Hom.preimage_top _).ge, appLE_top_top,
    appTop_polynomialPointEquiv, MvPolynomial.aeval_X]
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of ℂ)) _

/-- The coordinate functions are étale coordinates on `Spec ℂ[z₁, …, z_m]`. -/
theorem etale_polyCoords (m : ℕ) :
    Etale (AffineSpace.homOfVector ((⊤ : (PolyTest m).left.Opens).ι ≫ (PolyTest m).hom)
      (fun j ↦ sectionsCoordEquiv ⊤ (polyCoord m j))) := by
  have h : AffineSpace.homOfVector ((⊤ : (PolyTest m).left.Opens).ι ≫ (PolyTest m).hom)
      (fun j ↦ sectionsCoordEquiv ⊤ (polyCoord m j)) =
      (⊤ : (PolyTest m).left.Opens).ι ≫ (AffineSpace.SpecIso (Fin m) (.of ℂ)).inv := by
    apply AffineSpace.hom_ext
    · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.SpecIso_inv_over]
      change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin m) ℂ))) = _
      rw [MvPolynomial.algebraMap_eq]
    · intro j
      rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      erw [AffineSpace.SpecIso_inv_appTop_coord]
      change (⊤ : (PolyTest m).left.Opens).ι.appLE ⊤ ⊤ _ (polyCoord m j) = _
      rw [appLE_top_top]
  rw [h]
  infer_instance

theorem etaleCoordinateValues_poly (m : ℕ) (z : Fin m → ℂ) :
    etaleCoordinateValues (⊤ : (PolyTest m).left.Opens)
      (fun j ↦ sectionsCoordEquiv ⊤ (polyCoord m j)) (polynomialPointEquiv m z) = z := by
  funext j
  change complexLocalValue _ ⊤ ((sectionsCoordEquiv ⊤).symm
    (sectionsCoordEquiv ⊤ (polyCoord m j))) _ = z j
  rw [RingEquiv.symm_apply_apply, complexLocalValue_top_polyCoord]

/-- A scalar holomorphic function on the complex points of `Spec ℂ[z₁, …, z_m]` is analytic in
the coordinates. -/
theorem analyticAt_of_isComplexAnalyticAt_poly {m : ℕ} {f : complexPoints (PolyTest m) → ℂ}
    {z : Fin m → ℂ} (hf : IsComplexAnalyticAt f (polynomialPointEquiv m z)) :
    AnalyticAt ℂ (f ∘ polynomialPointEquiv m) z := by
  obtain ⟨U, hU, k, a, F, hF, hfe⟩ := hf
  have hv := etale_polyCoords m
  have hnhds : @nhds (RingPoint ℂ (PolyTest m) ℂ) (schemePointTopology ℂ (PolyTest m) ℂ)
      (polynomialPointEquiv m z) = 𝓝 (polynomialPointEquiv m z) := by
    rw [schemePointTopology_eq_affine]
  have hc : Tendsto (polynomialPointEquiv m) (𝓝 z)
      (@nhds (RingPoint ℂ (PolyTest m) ℂ) (schemePointTopology ℂ (PolyTest m) ℂ)
        (polynomialPointEquiv m z)) := by
    rw [hnhds]
    exact (polynomialPointEquiv m).continuous.continuousAt
  have hG : ∀ j : Fin k, ∃ G : (Fin m → ℂ) → ℂ, AnalyticAt ℂ G z ∧
      ∀ᶠ z' in 𝓝 z, complexLocalValue (PolyTest m) U (a j) (polynomialPointEquiv m z') =
        G z' := by
    intro j
    obtain ⟨G, hGa, hGe⟩ := exists_analyticAt_complexLocalValue hv (a j) hU trivial
    rw [etaleCoordinateValues_poly] at hGa
    refine ⟨G, hGa, ?_⟩
    filter_upwards [hc.eventually hGe] with z' hz'
    rw [hz', etaleCoordinateValues_poly]
  choose G hGa hGe using hG
  have hF' : AnalyticAt ℂ F (fun j ↦ G j z) := by
    convert hF using 1
    funext j
    exact (hGe j).self_of_nhds.symm
  have hcomp : AnalyticAt ℂ (fun z' ↦ F (fun j ↦ G j z')) z :=
    hF'.comp (AnalyticAt.pi fun j ↦ hGa j)
  apply hcomp.congr
  filter_upwards [hc.eventually hfe, eventually_all.2 hGe] with z' h1 h2
  rw [Function.comp_apply, h1]
  congr 1
  funext j
  exact (h2 j).symm

/-- The vector `(z₀, …, 1, …, zₙ₋₁)` of homogeneous coordinates in the chart of `X i`, with
polynomial entries. -/
abbrev fibreVector (i : Fin (n + 1)) : Fin (n + 1) → MvPolynomial (Fin n) ℂ :=
  Fin.insertNth i 1 MvPolynomial.X

/-- The affine chart `𝔸ⁿ ⟶ ℙⁿ_Y` of `X i` in the fibre over a complex point `y`. -/
def fibreMap (i : Fin (n + 1)) (y : complexPoints Y) : PolyTest n ⟶ complexProjectiveSpace n Y :=
  Over.homMk (U := PolyTest n) (V := complexProjectiveSpace n Y)
    (chartMap i ((PolyTest n).hom ≫ pointLeft y)
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv.hom.comp
        (chartEval i (fibreVector i) (by simp)))) (by
      change chartMap _ _ _ ≫ pullback.fst _ _ ≫ Y.hom = _
      rw [chartMap_fst_assoc, Category.assoc, Over.w (show ringTest ℂ ℂ ⟶ Y from y)]
      change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id])

theorem fibreMap_apply (i : Fin (n + 1)) (y : complexPoints Y) (z : Fin n → ℂ) :
    (schemePointTopCatFunctor ℂ ℂ).map (fibreMap Y i y) (polynomialPointEquiv n z) =
      fibrePoint Y i y z := by
  apply Over.OverMorphism.ext
  change pointLeft (polynomialPointEquiv n z) ≫ chartMap i _ _ = chartMap i (pointLeft y) _
  rw [comp_chartMap]
  congr 1
  · rw [← Category.assoc, Over.w (show ringTest ℂ ℂ ⟶ PolyTest n from polynomialPointEquiv n z)]
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) ≫ _ = _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  · rw [← RingHom.comp_assoc, chartEval_comp, chartEval_comp]
    apply chartEval_congr
    funext l
    simp only [Function.comp_apply]
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j, rfl⟩
    · simp only [fibreVector, Fin.insertNth_apply_same, map_one]
    · simp only [fibreVector, Fin.insertNth_apply_succAbove]
      exact (appTop_polynomialPointEquiv n z (MvPolynomial.X j)).trans
        (by rw [MvPolynomial.aeval_X])

/-- A scalar holomorphic function on `ℙⁿ_Y(ℂ)` is analytic along each affine fibre chart. -/
theorem analyticAt_fibrePoint (i : Fin (n + 1)) (y : complexPoints Y)
    {g : complexPoints (complexProjectiveSpace n Y) → ℂ} {z : Fin n → ℂ}
    (hg : IsComplexAnalyticAt g (fibrePoint Y i y z)) :
    AnalyticAt ℂ (fun z' ↦ g (fibrePoint Y i y z')) z := by
  have h := IsComplexAnalyticAt.pullback (fibreMap Y i y) (x := polynomialPointEquiv n z)
    (by rwa [fibreMap_apply])
  have h' := analyticAt_of_isComplexAnalyticAt_poly h
  convert h' using 1
  funext z'
  simp only [Function.comp_apply, fibreMap_apply]

end Fibre

end Langlands.Cohomology.ArtinComparison.TwistFrames
