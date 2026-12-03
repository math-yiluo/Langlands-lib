import Langlands.AlgebraicGeometry.AlgebraicSpace.AnalyticPointUniqueness
import Langlands.AlgebraicGeometry.AlgebraicSpace.EtaleChartTopologyFunctorial
import Langlands.AlgebraicGeometry.PointTopology.RationalSchemePoints
import Langlands.Geometry.Manifold.HomeomorphTransport

/-! # The analytic atlas on identity-test points of smooth schemes -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe u

open CategoryTheory Set Filter Topology
open _root_.AlgebraicGeometry
open scoped Manifold ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology AlgebraicSpace Langlands.Geometry.Manifold

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
variable {X Y : Over (Spec (CommRingCat.of K))} {n m : ℕ}

attribute [local instance] rationalSchemeTopology

/-- Identity-test points of a smooth scheme, with the scheme-chart topology, are homeomorphic
to the rational points of the associated algebraic space, with the étale-chart topology. -/
def rationalPointsHomeomorph (hX : SmoothOfRelativeDimension n X.hom) :
    letI := etaleChartTopology K ((schemeToSpace _).obj X)
    RationalPoint K X ≃ₜ RingPoints K ((schemeToSpace _).obj X) K :=
  letI := etaleChartTopology K ((schemeToSpace _).obj X)
  letI := schemePointTopology K X K
  let h := isHomeomorph_schemeRingPointsEquiv (completeHenselianValuedField K) X
    (isSmoothPureDimensional_scheme n X hX).1.1
  (rationalSchemePointHomeomorph K X).trans
    ((schemeRingPointsEquiv K X K).toHomeomorphOfContinuousOpen h.continuous h.isOpenMap).symm

/-- The canonical analytic charts transferred to the identity-test scheme points. -/
@[instance_reducible]
def smoothSchemePointCharts (hX : SmoothOfRelativeDimension n X.hom) :
    ChartedSpace (Fin n → K) (RationalPoint K X) :=
  letI := etaleChartTopology K ((schemeToSpace _).obj X)
  letI := smoothSpaceChartedSpace K n _ (isSmoothPureDimensional_scheme n X hX)
  pullbackChartedSpace (rationalPointsHomeomorph hX)

/-- Smooth scheme points of pure dimension are an analytic manifold. -/
theorem smoothSchemePointIsManifold (hX : SmoothOfRelativeDimension n X.hom) :
    letI := smoothSchemePointCharts hX
    IsManifold 𝓘(K, Fin n → K) ω (RationalPoint K X) := by
  letI := etaleChartTopology K ((schemeToSpace _).obj X)
  letI := smoothSpaceChartedSpace K n _ (isSmoothPureDimensional_scheme n X hX)
  haveI : IsManifold 𝓘(K, Fin n → K) ω (RingPoints K ((schemeToSpace _).obj X) K) :=
    smoothSpaceIsManifold K n _ (isSmoothPureDimensional_scheme n X hX)
  exact pullbackIsManifold 𝓘(K, Fin n → K) ω (rationalPointsHomeomorph hX)

/-- The transferred atlas makes the comparison with algebraic-space points a diffeomorphism. -/
def rationalPointsDiffeomorph (hX : SmoothOfRelativeDimension n X.hom) :
    letI := etaleChartTopology K ((schemeToSpace _).obj X)
    letI := smoothSpaceChartedSpace K n _ (isSmoothPureDimensional_scheme n X hX)
    letI := smoothSchemePointCharts hX
    Diffeomorph 𝓘(K, Fin n → K) 𝓘(K, Fin n → K)
      (RationalPoint K X) (RingPoints K ((schemeToSpace _).obj X) K) ω :=
  letI := etaleChartTopology K ((schemeToSpace _).obj X)
  letI := smoothSpaceChartedSpace K n _ (isSmoothPureDimensional_scheme n X hX)
  pullbackDiffeomorph 𝓘(K, Fin n → K) ω (rationalPointsHomeomorph hX)

theorem rationalPointsDiffeomorph_apply (hX : SmoothOfRelativeDimension n X.hom)
    (p : RationalPoint K X) : rationalPointsDiffeomorph hX p =
      (schemeRingPointsEquiv K X K).symm (rationalPointEquiv K X p) := rfl

theorem rationalPointsDiffeomorph_naturality (hX : SmoothOfRelativeDimension n X.hom)
    (hY : SmoothOfRelativeDimension m Y.hom) (f : X ⟶ Y) (p : RationalPoint K X) :
    RingPoints.map ((schemeToSpace _).map f) (rationalPointsDiffeomorph hX p) =
      rationalPointsDiffeomorph hY (p ≫ f) := by
  simp only [rationalPointsDiffeomorph_apply]
  apply (schemeRingPointsEquiv K Y K).injective
  exact (rationalPointEquiv_natural K f p).symm

/-- Postcomposition by a morphism between smooth pure-dimensional schemes is analytic. -/
theorem contMDiff_rationalSchemePointsMap (hX : SmoothOfRelativeDimension n X.hom)
    (hY : SmoothOfRelativeDimension m Y.hom) (f : X ⟶ Y) :
    letI := smoothSchemePointCharts hX
    letI := smoothSchemePointCharts hY
    ContMDiff 𝓘(K, Fin n → K) 𝓘(K, Fin m → K) ω (fun p : RationalPoint K X => p ≫ f) := by
  letI := etaleChartTopology K ((schemeToSpace _).obj X)
  letI := etaleChartTopology K ((schemeToSpace _).obj Y)
  letI := smoothSpaceChartedSpace K n _ (isSmoothPureDimensional_scheme n X hX)
  letI := smoothSpaceChartedSpace K m _ (isSmoothPureDimensional_scheme m Y hY)
  letI := smoothSchemePointCharts hX
  letI := smoothSchemePointCharts hY
  have heq : (fun p : RationalPoint K X => p ≫ f) =
      (rationalPointsDiffeomorph hY).symm ∘ RingPoints.map ((schemeToSpace _).map f) ∘
        rationalPointsDiffeomorph hX := by
    funext p
    apply (rationalPointsDiffeomorph hY).injective
    exact (rationalPointsDiffeomorph_naturality hX hY f p).symm.trans
      ((rationalPointsDiffeomorph hY).apply_symm_apply _).symm
  rw [heq]
  exact (rationalPointsDiffeomorph hY).symm.contMDiff.comp
    ((contMDiff_ringPointsMap (isSmoothPureDimensional_scheme n X hX)
      (isSmoothPureDimensional_scheme m Y hY) ((schemeToSpace _).map f)).comp
        (rationalPointsDiffeomorph hX).contMDiff)

/-- An étale morphism between smooth schemes of the same relative dimension is locally
an analytic diffeomorphism on their rational points. -/
theorem isLocalDiffeomorph_rationalSchemePointsMap (hX : SmoothOfRelativeDimension n X.hom)
    (hY : SmoothOfRelativeDimension n Y.hom) (f : X ⟶ Y) (hf : Etale f.left) :
    letI := smoothSchemePointCharts hX
    letI := smoothSchemePointCharts hY
    IsLocalDiffeomorph 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) ω
      (fun p : RationalPoint K X => p ≫ f) := by
  letI := etaleChartTopology K ((schemeToSpace _).obj X)
  letI := etaleChartTopology K ((schemeToSpace _).obj Y)
  letI := smoothSpaceChartedSpace K n _ (isSmoothPureDimensional_scheme n X hX)
  letI := smoothSpaceChartedSpace K n _ (isSmoothPureDimensional_scheme n Y hY)
  letI := smoothSchemePointCharts hX
  letI := smoothSchemePointCharts hY
  have h := isLocalDiffeomorph_ringPointsMap (isSmoothPureDimensional_scheme n X hX)
    (isSmoothPureDimensional_scheme n Y hY) ((schemeToSpace _).map f)
    (fun _ _ hφ => hφ.comp (isEtale_map f hf))
  have heq : (fun p : RationalPoint K X => p ≫ f) =
      (rationalPointsDiffeomorph hY).symm ∘ RingPoints.map ((schemeToSpace _).map f) ∘
        rationalPointsDiffeomorph hX := by
    funext p
    apply (rationalPointsDiffeomorph hY).injective
    exact (rationalPointsDiffeomorph_naturality hX hY f p).symm.trans
      ((rationalPointsDiffeomorph hY).apply_symm_apply _).symm
  rw [heq]
  intro p
  exact IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp _ _ ((rationalPointsDiffeomorph hX).isLocalDiffeomorph p)
      (h (rationalPointsDiffeomorph hX p)))
    ((rationalPointsDiffeomorph hY).symm.isLocalDiffeomorph _)

/-- Conversion from identity-test points to the affine regular atlas. -/
def smoothAffineRationalPointDiffeomorph [IsAffine X.left]
    (hX : SmoothOfRelativeDimension n X.hom) :
    letI := smoothSchemePointCharts hX
    letI := Analytic.smoothAffineChartedSpace K X n hX
    Diffeomorph 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) (RationalPoint K X) (RingPoint K X K) ω :=
  letI := etaleChartTopology K ((schemeToSpace _).obj X)
  letI := smoothSpaceChartedSpace K n _ (isSmoothPureDimensional_scheme n X hX)
  letI := smoothSchemePointCharts hX
  letI := Analytic.smoothAffineChartedSpace K X n hX
  (rationalPointsDiffeomorph hX).trans
    (affineSchemePointDiffeomorph n X hX (isSmoothPureDimensional_scheme n X hX)).symm

theorem smoothAffineRationalPointDiffeomorph_apply [IsAffine X.left]
    (hX : SmoothOfRelativeDimension n X.hom) (p : RationalPoint K X) :
    smoothAffineRationalPointDiffeomorph hX p = rationalPointEquiv K X p := by
  letI := etaleChartTopology K ((schemeToSpace _).obj X)
  letI := smoothSpaceChartedSpace K n _ (isSmoothPureDimensional_scheme n X hX)
  letI := smoothSchemePointCharts hX
  letI := Analytic.smoothAffineChartedSpace K X n hX
  have h : (schemeRingPointsEquiv K X K).symm (smoothAffineRationalPointDiffeomorph hX p) =
      (schemeRingPointsEquiv K X K).symm (rationalPointEquiv K X p) :=
    Diffeomorph.apply_symm_apply
      (affineSchemePointDiffeomorph n X hX (isSmoothPureDimensional_scheme n X hX))
      (rationalPointsDiffeomorph hX p)
  exact (schemeRingPointsEquiv K X K).symm.injective h

end Langlands.AlgebraicGeometry.PointManifold
