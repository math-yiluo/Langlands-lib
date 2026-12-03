import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemePoints
import Langlands.AlgebraicGeometry.PointTopology.AffineGroupProofs
import Langlands.GroupScheme.Torus.UnitsProductAffineReduction
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! # Open subschemes and products of smooth scheme points -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory Set Filter Topology
open _root_.AlgebraicGeometry
open scoped Manifold ContDiff TensorProduct

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology AlgebraicSpace

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
variable {X Y : Over (Spec (CommRingCat.of K))} {n m : ℕ}

attribute [local instance] rationalSchemeTopology

omit [CompleteSpace K] in
/-- Open subschemes of a smooth scheme are smooth of the same relative dimension. -/
theorem smoothOfRelativeDimension_openOver (hX : SmoothOfRelativeDimension n X.hom)
    (U : X.left.Opens) : SmoothOfRelativeDimension n (openOver K X U).hom := by
  have : SmoothOfRelativeDimension n X.hom := hX
  have h : SmoothOfRelativeDimension (0 + n) (U.ι ≫ X.hom) := inferInstance
  rw [Nat.zero_add] at h
  exact h

omit [CompleteSpace K] in
/-- Relative products of smooth schemes are smooth of the summed relative dimension. -/
theorem smoothOfRelativeDimension_tensor (hX : SmoothOfRelativeDimension n X.hom)
    (hY : SmoothOfRelativeDimension m Y.hom) :
    SmoothOfRelativeDimension (n + m) (X ⊗ Y).hom := by
  have hp : IsPullback (fst X Y).left (snd X Y).left X.hom Y.hom :=
    Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (fst X Y) (snd X Y)) (tensorProductIsBinaryProduct X Y)
  have : SmoothOfRelativeDimension n (snd X Y).left :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) hp hX
  have : SmoothOfRelativeDimension m Y.hom := hY
  rw [← (snd X Y).w]
  infer_instance

omit [CompleteSpace K] in
/-- Every identity-test point factors through an affine open subscheme. -/
theorem exists_affineRationalPoint (p : RationalPoint K X) :
    ∃ U : X.left.affineOpens, ∃ q : RationalPoint K (openOver K X U.1),
      q ≫ openOverι K X U.1 = p := by
  obtain ⟨U, q, hq⟩ := exists_affineOpenPoint K X K (rationalPointEquiv K X p)
  refine ⟨U, (rationalPointEquiv K _).symm q, ?_⟩
  apply (rationalPointEquiv K X).injective
  rw [rationalPointEquiv_natural, Equiv.apply_symm_apply]
  exact hq

omit [CompleteSpace K] in
/-- An identity-test point factors through each open subscheme containing its image. -/
theorem exists_rationalPoint_lift (U : X.left.Opens) (p : RationalPoint K X)
    (hp : p.left (IsLocalRing.closedPoint K) ∈ U) :
    ∃ q : RationalPoint K (openOver K X U), q ≫ openOverι K X U = p := by
  have hr : Set.range (rationalPointEquiv K X p).left ⊆ U := by
    rw [range_subset_open_iff_closedPoint, rationalPointEquiv_left]
    exact hp
  refine ⟨(rationalPointEquiv K _).symm (openPointLift K X K U (rationalPointEquiv K X p) hr), ?_⟩
  apply (rationalPointEquiv K X).injective
  rw [rationalPointEquiv_natural, Equiv.apply_symm_apply]
  exact openPointMap_lift K X K U _ hr

/-- The inclusion of an open subscheme is a local analytic diffeomorphism on points. -/
theorem isLocalDiffeomorph_openOverι (hX : SmoothOfRelativeDimension n X.hom)
    (U : X.left.Opens) :
    letI := smoothSchemePointCharts (smoothOfRelativeDimension_openOver hX U)
    letI := smoothSchemePointCharts hX
    IsLocalDiffeomorph 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) ω
      (fun p : RationalPoint K (openOver K X U) => p ≫ openOverι K X U) :=
  isLocalDiffeomorph_rationalSchemePointsMap (smoothOfRelativeDimension_openOver hX U) hX
    (openOverι K X U) (by change Etale U.ι; infer_instance)

omit [CompleteSpace K] in
theorem rationalPointEquiv_lift (p : RationalPoint K X) (q : RationalPoint K Y) :
    rationalPointEquiv K (X ⊗ Y) (lift p q) =
      lift (rationalPointEquiv K X p) (rationalPointEquiv K Y q) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [← rationalPointEquiv_natural, lift_fst]
    exact (lift_fst (rationalPointEquiv K X p) (rationalPointEquiv K Y q)).symm
  · rw [← rationalPointEquiv_natural, lift_snd]
    exact (lift_snd (rationalPointEquiv K X p) (rationalPointEquiv K Y q)).symm

/-- The pairing of two `K`-points into the product scheme, as a map of ring points. -/
def ringPointPair (q : RingPoint K X K × RingPoint K Y K) : RingPoint K (X ⊗ Y) K :=
  lift q.1 q.2

/-- Pairing of points of smooth affine schemes is analytic for the regular atlases. -/
theorem contMDiff_ringPointPair [IsAffine X.left] [IsAffine Y.left]
    (hX : SmoothOfRelativeDimension n X.hom) (hY : SmoothOfRelativeDimension m Y.hom) :
    letI := tensor_isAffine K X Y
    letI := Analytic.smoothAffineChartedSpace K X n hX
    letI := Analytic.smoothAffineChartedSpace K Y m hY
    letI := Analytic.smoothAffineChartedSpace K (X ⊗ Y) (n + m)
      (smoothOfRelativeDimension_tensor hX hY)
    ContMDiff (𝓘(K, Fin n → K).prod 𝓘(K, Fin m → K)) 𝓘(K, Fin (n + m) → K) ω
      (ringPointPair (K := K) (X := X) (Y := Y)) := by
  letI := tensor_isAffine K X Y
  letI := Analytic.smoothAffineChartedSpace K X n hX
  letI := Analytic.smoothAffineChartedSpace K Y m hY
  refine ((Analytic.smoothAffineRegularAtlas K (X ⊗ Y) (n + m)
    (smoothOfRelativeDimension_tensor hX hY)).contMDiff_iff_regularAnalytic _ _).2 ?_
  letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom ⊤
  letI := Scheme.TwoAffineOpenCover.algebraOfHom Y.hom ⊤
  obtain ⟨e, he⟩ := GroupScheme.UnitsProduct.exists_affine_product_sections_equiv K X Y
  intro c
  obtain ⟨t, rfl⟩ := e.surjective c
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    have h : (fun s : RingPoint K X K × RingPoint K Y K =>
        Analytic.regularEvaluation (ringPointPair s) (e (a ⊗ₜ b))) =
        (fun s => Analytic.regularEvaluation s.1 a) *
          (fun s => Analytic.regularEvaluation s.2 b) := by
      funext s
      rw [he]
      have h1 : Analytic.regularEvaluation (lift s.1 s.2) ((fst X Y).left.appTop a) =
          Analytic.regularEvaluation s.1 a := by
        have h := Analytic.regularEvaluation_postcomp (fst X Y) (lift s.1 s.2) a
        rw [lift_fst] at h
        exact h.symm
      have h2 : Analytic.regularEvaluation (lift s.1 s.2) ((snd X Y).left.appTop b) =
          Analytic.regularEvaluation s.2 b := by
        have h := Analytic.regularEvaluation_postcomp (snd X Y) (lift s.1 s.2) b
        rw [lift_snd] at h
        exact h.symm
      change _ = Analytic.regularEvaluation s.1 a * Analytic.regularEvaluation s.2 b
      rw [← h1, ← h2]
      exact map_mul (Analytic.regularEvaluation (lift s.1 s.2)) _ _
    rw [h]
    exact ((Analytic.smoothAffine_contMDiff_regularEvaluation K X n hX a).comp contMDiff_fst).mul
      ((Analytic.smoothAffine_contMDiff_regularEvaluation K Y m hY b).comp contMDiff_snd)
  | add x y hx hy =>
    have h : (fun s : RingPoint K X K × RingPoint K Y K =>
        Analytic.regularEvaluation (ringPointPair s) (e (x + y))) =
        (fun s => Analytic.regularEvaluation (ringPointPair s) (e x)) +
          (fun s => Analytic.regularEvaluation (ringPointPair s) (e y)) := by
      funext s
      rw [map_add]
      exact map_add _ _ _
    rw [h]
    exact hx.add hy

/-- Pairing of identity-test points of smooth affine schemes is analytic. -/
theorem contMDiff_rationalPointPair_affine [IsAffine X.left] [IsAffine Y.left]
    (hX : SmoothOfRelativeDimension n X.hom) (hY : SmoothOfRelativeDimension m Y.hom) :
    letI := smoothSchemePointCharts hX
    letI := smoothSchemePointCharts hY
    letI := smoothSchemePointCharts (smoothOfRelativeDimension_tensor hX hY)
    ContMDiff (𝓘(K, Fin n → K).prod 𝓘(K, Fin m → K)) 𝓘(K, Fin (n + m) → K) ω
      (fun q : RationalPoint K X × RationalPoint K Y => lift q.1 q.2) := by
  haveI := tensor_isAffine K X Y
  let hXY := smoothOfRelativeDimension_tensor hX hY
  letI := smoothSchemePointCharts hX
  letI := smoothSchemePointCharts hY
  letI := smoothSchemePointCharts hXY
  letI := Analytic.smoothAffineChartedSpace K X n hX
  letI := Analytic.smoothAffineChartedSpace K Y m hY
  letI := Analytic.smoothAffineChartedSpace K (X ⊗ Y) (n + m) hXY
  have key : (fun q : RationalPoint K X × RationalPoint K Y => lift q.1 q.2) =
      (smoothAffineRationalPointDiffeomorph hXY).symm ∘ ringPointPair ∘
          Prod.map (smoothAffineRationalPointDiffeomorph hX)
            (smoothAffineRationalPointDiffeomorph hY) := by
    funext q
    apply (smoothAffineRationalPointDiffeomorph hXY).injective
    refine Eq.trans ?_ ((smoothAffineRationalPointDiffeomorph hXY).apply_symm_apply _).symm
    change smoothAffineRationalPointDiffeomorph hXY (lift q.1 q.2) =
      ringPointPair (smoothAffineRationalPointDiffeomorph hX q.1,
        smoothAffineRationalPointDiffeomorph hY q.2)
    rw [smoothAffineRationalPointDiffeomorph_apply, smoothAffineRationalPointDiffeomorph_apply,
      smoothAffineRationalPointDiffeomorph_apply]
    exact rationalPointEquiv_lift q.1 q.2
  rw [key]
  exact (smoothAffineRationalPointDiffeomorph hXY).symm.contMDiff.comp
    ((contMDiff_ringPointPair hX hY).comp
      ((smoothAffineRationalPointDiffeomorph hX).contMDiff.prodMap
        (smoothAffineRationalPointDiffeomorph hY).contMDiff))

/-- Pairing of identity-test points of smooth schemes is analytic. -/
theorem contMDiff_rationalPointPair (hX : SmoothOfRelativeDimension n X.hom)
    (hY : SmoothOfRelativeDimension m Y.hom) :
    letI := smoothSchemePointCharts hX
    letI := smoothSchemePointCharts hY
    letI := smoothSchemePointCharts (smoothOfRelativeDimension_tensor hX hY)
    ContMDiff (𝓘(K, Fin n → K).prod 𝓘(K, Fin m → K)) 𝓘(K, Fin (n + m) → K) ω
      (fun q : RationalPoint K X × RationalPoint K Y => lift q.1 q.2) := by
  letI := smoothSchemePointCharts hX
  letI := smoothSchemePointCharts hY
  letI := smoothSchemePointCharts (smoothOfRelativeDimension_tensor hX hY)
  rintro ⟨p, q⟩
  obtain ⟨U, p', rfl⟩ := exists_affineRationalPoint p
  obtain ⟨V, q', rfl⟩ := exists_affineRationalPoint q
  haveI : IsAffine (openOver K X U.1).left := U.2
  haveI : IsAffine (openOver K Y V.1).left := V.2
  have hU := smoothOfRelativeDimension_openOver hX U.1
  have hV := smoothOfRelativeDimension_openOver hY V.1
  letI := smoothSchemePointCharts hU
  letI := smoothSchemePointCharts hV
  letI := smoothSchemePointCharts (smoothOfRelativeDimension_tensor hU hV)
  have lU := isLocalDiffeomorph_openOverι hX U.1 p'
  have lV := isLocalDiffeomorph_openOverι hY V.1 q'
  let σ : RationalPoint K X × RationalPoint K Y →
      RationalPoint K (openOver K X U.1) × RationalPoint K (openOver K Y V.1) :=
    Prod.map lU.localInverse lV.localInverse
  let pairUV : RationalPoint K (openOver K X U.1) × RationalPoint K (openOver K Y V.1) →
      RationalPoint K (openOver K X U.1 ⊗ openOver K Y V.1) := fun r => lift r.1 r.2
  let post : RationalPoint K (openOver K X U.1 ⊗ openOver K Y V.1) →
      RationalPoint K (X ⊗ Y) := fun r => r ≫ (openOverι K X U.1 ⊗ₘ openOverι K Y V.1)
  have hσ : ContMDiffAt (𝓘(K, Fin n → K).prod 𝓘(K, Fin m → K))
      (𝓘(K, Fin n → K).prod 𝓘(K, Fin m → K)) ω σ
      (p' ≫ openOverι K X U.1, q' ≫ openOverι K Y V.1) :=
    lU.contMDiffAt_localInverse.prodMap lV.contMDiffAt_localInverse
  have hpair : ContMDiffAt (𝓘(K, Fin n → K).prod 𝓘(K, Fin m → K)) 𝓘(K, Fin (n + m) → K) ω
      pairUV (σ (p' ≫ openOverι K X U.1, q' ≫ openOverι K Y V.1)) :=
    contMDiff_rationalPointPair_affine hU hV _
  have hpost : ContMDiffAt 𝓘(K, Fin (n + m) → K) 𝓘(K, Fin (n + m) → K) ω post
      (pairUV (σ (p' ≫ openOverι K X U.1, q' ≫ openOverι K Y V.1))) :=
    contMDiff_rationalSchemePointsMap (smoothOfRelativeDimension_tensor hU hV)
      (smoothOfRelativeDimension_tensor hX hY) _ _
  refine ((hpost.comp _ hpair).comp _ hσ).congr_of_eventuallyEq ?_
  filter_upwards [Filter.Tendsto.eventually
      (continuousAt_fst (p := (p' ≫ openOverι K X U.1, q' ≫ openOverι K Y V.1)))
      lU.localInverse_eventuallyEq_right,
    Filter.Tendsto.eventually
      (continuousAt_snd (p := (p' ≫ openOverι K X U.1, q' ≫ openOverι K Y V.1)))
      lV.localInverse_eventuallyEq_right] with r hr1 hr2
  change lU.localInverse r.1 ≫ openOverι K X U.1 = r.1 at hr1
  change lV.localInverse r.2 ≫ openOverι K Y V.1 = r.2 at hr2
  change lift r.1 r.2 = lift (lU.localInverse r.1) (lV.localInverse r.2) ≫
    (openOverι K X U.1 ⊗ₘ openOverι K Y V.1)
  rw [lift_map, hr1, hr2]

end Langlands.AlgebraicGeometry.PointManifold
