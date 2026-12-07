import Langlands.Cohomology.ArtinComparison.CocycleAffineBundlePoints
import Langlands.Cohomology.ArtinComparison.ComplexAnalyticSmoothPoints

/-!
# Analyticity of the glued section of a cocycle bundle

A map from a complex manifold to the identity-test points of relative affine space over an affine
smooth complex scheme is analytic for the point charts when its base point and its coordinate
values are analytic (`contMDiff_affineSpaceOver`). Applied in the tagged affine charts of the
affine bundle of a regular matrix cocycle, this shows that the section `pointSection` built from
holomorphic coordinate vectors satisfying the holomorphic cocycle law is analytic from the point
manifold of the base to the point manifold of the total space (`contMDiff_pointSection`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped Manifold ContDiff
open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold

namespace Langlands.Cohomology.ArtinComparison

attribute [local instance] rationalSchemeTopology

local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "complexValue" => (Scheme.ΓSpecIso (CommRingCat.of ℂ))

/-- Every global function on relative affine space over an affine base is a polynomial in the
coordinates whose coefficients are pulled back from the base. -/
theorem exists_eval₂_affineSpaceCoord {κ : Type} {S : Scheme} [IsAffine S]
    (b : Γ(𝔸(κ; S), ⊤)) :
    ∃ P : MvPolynomial κ Γ(S, ⊤),
      MvPolynomial.eval₂ (𝔸(κ; S) ↘ S).appTop.hom (AffineSpace.coord S) P = b := by
  refine ⟨(Scheme.ΓSpecIso _).hom ((AffineSpace.isoOfIsAffine κ S).inv.appTop b), ?_⟩
  have h := congrArg (fun f : 𝔸(κ; S) ⟶ 𝔸(κ; S) => f.appTop.hom b)
    (AffineSpace.isoOfIsAffine κ S).hom_inv_id
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
    AffineSpace.isoOfIsAffine_hom_appTop, CommRingCat.hom_ofHom, MvPolynomial.coe_eval₂Hom,
    Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply] at h
  exact h

/-- For an affine complex scheme `X` smooth of pure relative dimension `n`, regular evaluation at
the image of an identity-test point in the affine regular atlas is the value of the pulled-back
global function. -/
theorem regularEvaluation_smoothAffineRationalPointDiffeomorph {X : Over CSpec} [IsAffine X.left]
    {n : ℕ} (hX : SmoothOfRelativeDimension n X.hom) (q : RationalPoint ℂ X)
    (c : AffineCoordinateRing ℂ X) :
    Analytic.regularEvaluation (smoothAffineRationalPointDiffeomorph hX q) c =
      (complexValue).hom (q.left.appTop c) := by
  rw [smoothAffineRationalPointDiffeomorph_apply]
  have h := congrArg (fun φ : AffineCoordinateRing ℂ X →+* ℂ => φ c)
    (Analytic.regularEvaluation_eq_pullback (rationalPointEquiv ℂ X q))
  refine h.trans ?_
  simp only [rationalPointEquiv_left]
  rfl

/-- The relative affine space with coordinates `κ` over a complex scheme `B`. -/
abbrev affineSpaceOver (κ : Type) (B : Over CSpec) : Over CSpec :=
  Over.mk ((𝔸(κ; B.left) ↘ B.left) ≫ B.hom)

instance (κ : Type) (B : Over CSpec) [IsAffine B.left] : IsAffine (affineSpaceOver κ B).left :=
  inferInstanceAs (IsAffine 𝔸(κ; B.left))

/-- The projection of the relative affine space to its base. -/
def affineSpaceOverProj (κ : Type) (B : Over CSpec) : affineSpaceOver κ B ⟶ B :=
  Over.homMk (show 𝔸(κ; B.left) ⟶ B.left from 𝔸(κ; B.left) ↘ B.left)

variable {B : Over CSpec} [IsAffine B.left] {n d : ℕ} {κ : Type}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Let `B` be an affine complex scheme smooth of pure relative dimension `n`, and suppose the
relative affine space with coordinates `κ` over `B` is smooth of pure relative dimension `d` over
`Spec ℂ`. A family of its identity-test points is analytic for the point charts when its image in
`B` is analytic and every coordinate value is analytic. -/
theorem contMDiff_affineSpaceOver (hB : SmoothOfRelativeDimension n B.hom)
    (hA : SmoothOfRelativeDimension d (affineSpaceOver κ B).hom)
    (f : M → RationalPoint ℂ (affineSpaceOver κ B))
    (hbase : letI := smoothSchemePointCharts hB
      ContMDiff I 𝓘(ℂ, Fin n → ℂ) ω (fun t => f t ≫ affineSpaceOverProj κ B))
    (hcoord : ∀ k, ContMDiff I 𝓘(ℂ, ℂ) ω
      (fun t => (complexValue).hom ((show CSpec ⟶ 𝔸(κ; B.left) from (f t).left).appTop
        (AffineSpace.coord B.left k)))) :
    letI := smoothSchemePointCharts hA
    ContMDiff I 𝓘(ℂ, Fin d → ℂ) ω f := by
  let _ := smoothSchemePointCharts hA
  let _ := smoothSchemePointCharts hB
  let _ := Analytic.smoothAffineChartedSpace ℂ (affineSpaceOver κ B) d hA
  let _ := Analytic.smoothAffineChartedSpace ℂ B n hB
  let D := smoothAffineRationalPointDiffeomorph hA
  let DB := smoothAffineRationalPointDiffeomorph hB
  have key : ContMDiff I 𝓘(ℂ, Fin d → ℂ) ω (fun t => D (f t)) := by
    refine ((Analytic.smoothAffineRegularAtlas ℂ (affineSpaceOver κ B) d
      hA).contMDiff_iff_regularAnalytic I _).2 ?_
    intro b
    obtain ⟨P, rfl⟩ := exists_eval₂_affineSpaceCoord (κ := κ) (S := B.left) b
    simp only [D, regularEvaluation_smoothAffineRationalPointDiffeomorph]
    induction P using MvPolynomial.induction_on with
    | C c =>
      have h (t : M) : (complexValue).hom ((f t).left.appTop
          (MvPolynomial.eval₂ (𝔸(κ; B.left) ↘ B.left).appTop.hom (AffineSpace.coord B.left)
            (MvPolynomial.C c))) =
          Analytic.regularEvaluation (DB (f t ≫ affineSpaceOverProj κ B)) c := by
        rw [regularEvaluation_smoothAffineRationalPointDiffeomorph, MvPolynomial.eval₂_C]
        rfl
      simp only [h]
      exact ((Analytic.smoothAffine_contMDiff_regularEvaluation ℂ B n hB c).comp
        DB.contMDiff).comp hbase
    | add P Q hP hQ =>
      simp only [MvPolynomial.eval₂_add, map_add]
      exact hP.add hQ
    | mul_X P k hP =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul]
      exact hP.mul (hcoord k)
  have h := D.symm.contMDiff.comp key
  convert h using 1
  funext t
  simp

namespace CocycleAffineBundle

variable {R : Over CSpec} {ι : Type} {U : ι → R.left.Opens}
  (hU : ⨆ a, U a = ⊤)
  {κ : ι → Type} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
  (g : ∀ a b, Matrix (κ a) (κ b) Γ(R.left, U a ⊓ U b)) (hg : IsRegularMatrixCocycle U g)
  (v : ∀ a, κ a → complexHolomorphicSections R (complexZariskiOpen R (U a)))

/-- Let `R` be smooth of pure relative dimension `n` over `Spec ℂ`. If the number of coordinates
is `r` on each nonempty member of the cover, the total space of the cocycle bundle is smooth of
pure relative dimension `r + n` over `Spec ℂ`. -/
theorem smoothOfRelativeDimension_totalOver {n : ℕ} (hR : SmoothOfRelativeDimension n R.hom)
    {r : ℕ} (hr : ∀ a, (U a : Set R.left).Nonempty → Nat.card (κ a) = r) :
    SmoothOfRelativeDimension (r + n) (totalOver hU g hg).hom := by
  have := smoothOfRelativeDimension_projection hU g hg hr
  have := hR
  exact inferInstanceAs (SmoothOfRelativeDimension (r + n) (projection hU g hg ≫ R.hom))

/-- The point of the relative affine chart over an open subscheme `V ≤ U a` given by the values
of the holomorphic coordinate vector `v a` at a complex point of `V`. -/
def chartPoint {a : ι} {V : R.left.Opens} (hVa : V ≤ U a)
    (q : RationalPoint ℂ (openOver ℂ R V)) :
    RationalPoint ℂ (affineSpaceOver (κ a) (openOver ℂ R V)) :=
  Over.homMk (pointInChart v (q ≫ openOverι ℂ R V) ⟨a, V, hVa⟩ (mem_of_openOverι V q)) (by
    change pointInChart v (q ≫ openOverι ℂ R V) ⟨a, V, hVa⟩ (mem_of_openOverι V q) ≫
      (𝔸(κ a; (V : Scheme)) ↘ (V : Scheme)) ≫ V.ι ≫ R.hom = 𝟙 CSpec
    rw [pointInChart_over_assoc, pointInOpen_ι_assoc]
    exact Over.w (q ≫ openOverι ℂ R V))

/-- The tagged chart as a morphism of complex schemes into the total space. -/
def chartOver {a : ι} {V : R.left.Opens} (hVa : V ≤ U a) :
    affineSpaceOver (κ a) (openOver ℂ R V) ⟶ totalOver hU g hg :=
  Over.homMk (chart hU g hg ⟨a, V, hVa⟩) (by
    change chart hU g hg ⟨a, V, hVa⟩ ≫ projection hU g hg ≫ R.hom =
      (𝔸(κ a; (V : Scheme)) ↘ (V : Scheme)) ≫ V.ι ≫ R.hom
    rw [chart_projection_assoc])

omit [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] in
/-- The chart point lies over the given point of `V`. -/
theorem chartPoint_proj {a : ι} {V : R.left.Opens} (hVa : V ≤ U a)
    (q : RationalPoint ℂ (openOver ℂ R V)) :
    chartPoint v hVa q ≫ affineSpaceOverProj (κ a) (openOver ℂ R V) = q := by
  apply Over.OverMorphism.ext
  change pointInChart v (q ≫ openOverι ℂ R V) ⟨a, V, hVa⟩ (mem_of_openOverι V q) ≫
    (𝔸(κ a; (V : Scheme)) ↘ (V : Scheme)) = q.left
  rw [pointInChart_over]
  apply (cancel_mono V.ι).1
  rw [pointInOpen_ι]
  rfl

omit [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] in
/-- The coordinates of the chart point are the values of the holomorphic coordinate vector. -/
theorem chartPoint_coord {a : ι} {V : R.left.Opens} (hVa : V ≤ U a)
    (q : RationalPoint ℂ (openOver ℂ R V)) (k : κ a) :
    (complexValue).hom ((show CSpec ⟶ 𝔸(κ a; (openOver ℂ R V).left) from
      (chartPoint v hVa q).left).appTop (AffineSpace.coord _ k)) =
      (v a k).1 (openOverPoint hVa q) := by
  change (complexValue).hom ((pointInChart v (q ≫ openOverι ℂ R V) ⟨a, V, hVa⟩
    (mem_of_openOverι V q)).appTop (AffineSpace.coord (V : Scheme) k)) = _
  rw [pointInChart_coord, Iso.inv_hom_id_apply]
  rfl

/-- If the coordinate vectors satisfy the holomorphic cocycle law, then for an open `V ≤ U a`
the glued section at the image of a complex point of `V` is the chart point followed by the
chart. -/
theorem pointSection_openOverι (hv : IsHolomorphicCocycleSection R U g v) {a : ι}
    {V : R.left.Opens} (hVa : V ≤ U a) (q : RationalPoint ℂ (openOver ℂ R V)) :
    pointSection hU g hg v (q ≫ openOverι ℂ R V) = chartPoint v hVa q ≫ chartOver hU g hg hVa := by
  apply Over.OverMorphism.ext
  rw [pointSection_left hU g hg v hv _ ⟨a, V, hVa⟩ (mem_of_openOverι V q)]
  rfl

/-- Let `R` be a complex scheme smooth of pure relative dimension `n`, with a Zariski cover `U`
whose nonempty members all carry `r` coordinates, a regular matrix cocycle `g`, and holomorphic
coordinate vectors `v` satisfying the holomorphic cocycle law. The glued section on complex points
is analytic from the point manifold of `R` to the point manifold of the total space, of pure
relative dimension `r + n`. -/
theorem contMDiff_pointSection {n : ℕ} (hR : SmoothOfRelativeDimension n R.hom) {r : ℕ}
    (hr : ∀ a, (U a : Set R.left).Nonempty → Nat.card (κ a) = r)
    (hv : IsHolomorphicCocycleSection R U g v) :
    letI := smoothSchemePointCharts hR
    letI := smoothSchemePointCharts (smoothOfRelativeDimension_totalOver hU g hg hR hr)
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (r + n) → ℂ) ω (pointSection hU g hg v) := by
  let _ := smoothSchemePointCharts hR
  let hT := smoothOfRelativeDimension_totalOver hU g hg hR hr
  let _ := smoothSchemePointCharts hT
  intro p₀
  obtain ⟨a, ha⟩ : ∃ a, p₀.left (IsLocalRing.closedPoint ℂ) ∈ U a :=
    TopologicalSpace.Opens.mem_iSup.mp (hU.symm ▸ (show p₀.left (IsLocalRing.closedPoint ℂ) ∈
      (⊤ : R.left.Opens) from trivial))
  obtain ⟨V, hV, hpV, hVa⟩ := exists_isAffineOpen_mem_and_subset ha
  have : IsAffine (openOver ℂ R V).left := hV
  have hVne : (U a : Set R.left).Nonempty := ⟨_, ha⟩
  obtain ⟨q₀, rfl⟩ := exists_rationalPoint_lift V p₀ hpV
  let hB := smoothOfRelativeDimension_openOver hR V
  let _ := smoothSchemePointCharts hB
  have hA : SmoothOfRelativeDimension (r + n) (affineSpaceOver (κ a) (openOver ℂ R V)).hom := by
    have := AffineSpace.smoothOfRelativeDimension_of_card_eq (S := (openOver ℂ R V).left)
      (hr a hVne)
    have := hB
    exact inferInstanceAs (SmoothOfRelativeDimension (r + n)
      ((𝔸(κ a; (openOver ℂ R V).left) ↘ (openOver ℂ R V).left) ≫ (openOver ℂ R V).hom))
  let _ := smoothSchemePointCharts hA
  have hG : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (r + n) → ℂ) ω (chartPoint v hVa) := by
    refine contMDiff_affineSpaceOver hB hA _ ?_ (fun k => ?_)
    · simp only [chartPoint_proj]
      exact contMDiff_id
    · refine (contMDiff_holomorphicSection hR hVa (v a k)).congr fun q => ?_
      exact chartPoint_coord v hVa q k
  have hc := contMDiff_rationalSchemePointsMap hA hT (chartOver hU g hg hVa)
  have l := isLocalDiffeomorph_openOverι hR V q₀
  have hloc : pointSection hU g hg v =ᶠ[𝓝 (q₀ ≫ openOverι ℂ R V)]
      fun p => chartPoint v hVa (l.localInverse p) ≫ chartOver hU g hg hVa := by
    filter_upwards [l.localInverse_eventuallyEq_right] with p hp
    change l.localInverse p ≫ openOverι ℂ R V = p at hp
    rw [← pointSection_openOverι hU g hg v hv hVa, hp]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hloc
  exact (hc _).comp _ ((hG _).comp _ l.contMDiffAt_localInverse)

end CocycleAffineBundle

end Langlands.Cohomology.ArtinComparison
