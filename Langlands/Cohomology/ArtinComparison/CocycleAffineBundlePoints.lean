import Langlands.Cohomology.ArtinComparison.CocycleAffineBundle

/-!
# Pointwise sections of an affine cocycle bundle

Let `R` be a scheme over `Spec ℂ` with a Zariski cover `U` and a regular matrix cocycle `g`, and
let `v` be a family of holomorphic coordinate vectors on the complex points of the cover members
satisfying the cocycle law of `IsHolomorphicCocycleSection`. This file builds the complex point
`pointSection p` of the affine bundle `totalSpace` over each complex point `p` of `R`: in the
affine chart of a cover member containing `p`, its coordinates are the values of `v` at `p`.
`exists_regular_of_section` shows conversely that an algebraic section of the projection whose
complex points are the `pointSection p` has regular chart coordinates analytifying to `v`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison.CocycleAffineBundle

local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "complexValue" => (Scheme.ΓSpecIso (CommRingCat.of ℂ))

variable {R : Over CSpec} {ι : Type} {U : ι → R.left.Opens}
  (hU : ⨆ a, U a = ⊤)
  {κ : ι → Type} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
  (g : ∀ a b, Matrix (κ a) (κ b) Γ(R.left, U a ⊓ U b)) (hg : IsRegularMatrixCocycle U g)
  (v : ∀ a, κ a → complexHolomorphicSections R (complexZariskiOpen R (U a)))

/-- The total space with its structure morphism to the complex base. -/
def totalOver : Over CSpec := Over.mk (projection hU g hg ≫ R.hom)

/-- Projection of the total space as a morphism over the complex base. -/
def projectionOver : totalOver hU g hg ⟶ R := Over.homMk (projection hU g hg)

/-- Factor a complex point through an open containing its closed-point image. -/
def pointInOpen (p : RationalPoint ℂ R) (W : R.left.Opens)
    (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ W) : CSpec ⟶ (W : Scheme) :=
  IsOpenImmersion.lift W.ι p.left (by
    have h := (range_subset_open_iff_closedPoint (U := W) (p := rationalPointEquiv ℂ R p)).mpr
      (by rw [rationalPointEquiv_left]; exact hp)
    rw [rationalPointEquiv_left] at h
    rw [Scheme.Opens.range_ι]
    exact h)

/-- A complex point whose closed point lies in `W`, as a point of the complex Zariski open. -/
def zariskiPoint (p : RationalPoint ℂ R) (W : R.left.Opens)
    (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ W) : complexZariskiOpen R W :=
  ⟨rationalPointEquiv ℂ R p, by
    change ((rationalPointEquiv ℂ R).symm (rationalPointEquiv ℂ R p)).left
      (IsLocalRing.closedPoint ℂ) ∈ W
    simpa using hp⟩

/-- The factored point composes with the open immersion to the original point. -/
@[reassoc (attr := simp)]
lemma pointInOpen_ι (p : RationalPoint ℂ R) (W : R.left.Opens)
    (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ W) :
    pointInOpen p W hp ≫ W.ι = p.left :=
  IsOpenImmersion.lift_fac _ _ _

/-- Restriction to the top sections of a smaller open is the section map of its open
immersion. -/
lemma restrictTop_eq_appLE {W W' : R.left.Opens} (h : W ≤ W') :
    restrictTop h =
      W.ι.appLE W' ⊤ ((W.ι_preimage_self).ge.trans (W.ι.preimage_mono h)) := by
  rw [restrictTop, Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE, ← Functor.map_comp]
  congr 1

private lemma appLE_congr_eq {X Y : Scheme} {f f' : X ⟶ Y} (hf : f = f') (U : Y.Opens)
    (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ f' ⁻¹ᵁ U) : f.appLE U V e = f'.appLE U V e' := by
  subst hf
  rfl

private lemma evaluate_appLE_congr {p q : RationalPoint ℂ R} (e : p = q) (W : R.left.Opens)
    (hp : ⊤ ≤ p.left ⁻¹ᵁ W) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) (a : Γ(R.left, W)) :
    (complexValue).hom (p.left.appLE W ⊤ hp a) = (complexValue).hom (q.left.appLE W ⊤ hq a) := by
  subst e
  rfl

/-- Evaluating the restriction of a regular function at a complex point gives its local value. -/
lemma evaluate_restrictTop {W W' : R.left.Opens} (h : W ≤ W') (p : RationalPoint ℂ R)
    (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ W) (a : Γ(R.left, W')) :
    (complexValue).hom ((pointInOpen p W hp).appTop (restrictTop h a)) =
      complexLocalValue R W' a (zariskiPoint p W' (h hp)).1 := by
  have he :
      restrictTop h ≫ (pointInOpen p W hp).appTop =
        p.left.appLE W' ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem p.left (h hp)).ge := by
    rw [restrictTop_eq_appLE, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE,
      Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_eq (pointInOpen_ι p W hp) _ _ _ _
  rw [← complexSectionEvaluate_apply]
  calc (complexValue).hom ((pointInOpen p W hp).appTop (restrictTop h a))
      = (complexValue).hom (p.left.appLE W' ⊤
          (Scheme.preimage_eq_top_of_closedPoint_mem p.left (h hp)).ge a) := by
        rw [← he]
        rfl
    _ = (complexValue).hom
          (((rationalPointEquiv ℂ R).symm (zariskiPoint p W' (h hp)).1).left.appLE W' ⊤
            (Scheme.preimage_eq_top_of_closedPoint_mem _ (zariskiPoint p W' (h hp)).2).ge a) :=
        evaluate_appLE_congr (Equiv.symm_apply_apply (rationalPointEquiv ℂ R) p).symm W' _ _ a
    _ = complexSectionEvaluate (zariskiPoint p W' (h hp)) a := rfl

/-- The input coordinate value at a point in a tagged chart. -/
def coordinateValue (p : RationalPoint ℂ R) (i : Chart U)
    (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ i.opens) (k : κ i.tag) : ℂ :=
  (v i.tag k).1 (zariskiPoint p (U i.tag) (i.le_tag hp))

/-- The point of the relative affine chart specified by the input vector. -/
def pointInChart (p : RationalPoint ℂ R) (i : Chart U)
    (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ i.opens) : CSpec ⟶ 𝔸(κ i.tag; i.opens) :=
  AffineSpace.homOfVector (pointInOpen p i.opens hp)
    (fun k => (complexValue).inv (coordinateValue v p i hp k))

omit [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] in
/-- The chart point lies over the factored base point. -/
@[reassoc (attr := simp)]
lemma pointInChart_over (p : RationalPoint ℂ R) (i : Chart U)
    (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ i.opens) :
    pointInChart v p i hp ≫ 𝔸(κ i.tag; i.opens) ↘ (i.opens : Scheme) =
      pointInOpen p i.opens hp :=
  AffineSpace.homOfVector_over _ _

omit [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] in
/-- The chart point has the input coordinate values. -/
@[simp]
lemma pointInChart_coord (p : RationalPoint ℂ R) (i : Chart U)
    (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ i.opens) (k : κ i.tag) :
    (pointInChart v p i hp).appTop (AffineSpace.coord (i.opens : Scheme) k) =
      (complexValue).inv (coordinateValue v p i hp k) :=
  AffineSpace.homOfVector_appTop_coord _ _ _

private def evaluateHolomorphic {W : R.left.Opens} (r : complexZariskiOpen R W) :
    complexHolomorphicSections R (complexZariskiOpen R W) →+* ℂ where
  toFun f := f.1 r
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

omit [∀ a, DecidableEq (κ a)] in
include g in
private lemma coordinateValue_cocycle (hv : IsHolomorphicCocycleSection R U g v)
    (p : RationalPoint ℂ R) (i j : Chart U)
    (hi : p.left (IsLocalRing.closedPoint ℂ) ∈ i.opens)
    (hj : p.left (IsLocalRing.closedPoint ℂ) ∈ j.opens) :
    coordinateValue v p j hj =
      (g j.tag i.tag).map
        (fun a => complexLocalValue R (U j.tag ⊓ U i.tag) a
          (zariskiPoint p (U j.tag ⊓ U i.tag) ⟨j.le_tag hj, i.le_tag hi⟩).1) *ᵥ
      coordinateValue v p i hi := by
  let r : complexZariskiOpen R (U j.tag ⊓ U i.tag) :=
    zariskiPoint p (U j.tag ⊓ U i.tag) ⟨j.le_tag hj, i.le_tag hi⟩
  funext k
  have hh := congrArg (fun w => evaluateHolomorphic r (w k)) (hv j.tag i.tag)
  rw [RingHom.map_mulVec] at hh
  exact hh

omit [∀ a, DecidableEq (κ a)] in
/-- The point in a smaller affine chart maps to the point in the larger chart. -/
lemma pointInChart_transition (hv : IsHolomorphicCocycleSection R U g v)
    (p : RationalPoint ℂ R) {i j : Chart U} (hij : i ⟶ j)
    (hi : p.left (IsLocalRing.closedPoint ℂ) ∈ i.opens) :
    pointInChart v p i hi ≫ transition g hij =
      pointInChart v p j ((leOfHom hij : i.opens ≤ j.opens) hi) := by
  let hj : p.left (IsLocalRing.closedPoint ℂ) ∈ j.opens :=
    (leOfHom hij : i.opens ≤ j.opens) hi
  apply AffineSpace.hom_ext
  · rw [transition, Category.assoc, linearTransition_over, pointInChart_over_assoc, pointInChart_over]
    rw [← cancel_mono j.opens.ι, Category.assoc, Scheme.homOfLE_ι, pointInOpen_ι, pointInOpen_ι]
  · intro k
    apply (ConcreteCategory.bijective_of_isIso (complexValue).hom).1
    let ev : Γ(𝔸(κ i.tag; i.opens), ⊤) →+* ℂ :=
      ((pointInChart v p i hi).appTop ≫ (complexValue).hom).hom
    have hcoord (m : κ i.tag) :
        ev (AffineSpace.coord (i.opens : Scheme) m) = coordinateValue v p i hi m := by
      change (complexValue).hom
        ((pointInChart v p i hi).appTop (AffineSpace.coord (i.opens : Scheme) m)) = _
      rw [pointInChart_coord, CommRingCat.hom_inv_apply]
    have hmat (h : i.opens ≤ U j.tag ⊓ U i.tag) (l : κ j.tag) (m : κ i.tag) :
        ev ((𝔸(κ i.tag; i.opens) ↘ (i.opens : Scheme)).appTop (matrixOn g j.tag i.tag h l m)) =
          complexLocalValue R (U j.tag ⊓ U i.tag) (g j.tag i.tag l m)
            (zariskiPoint p (U j.tag ⊓ U i.tag) (h hi)).1 := by
      change (complexValue).hom (((𝔸(κ i.tag; i.opens) ↘ (i.opens : Scheme)).appTop ≫
        (pointInChart v p i hi).appTop) (restrictTop h (g j.tag i.tag l m))) = _
      rw [← Scheme.Hom.comp_appTop, pointInChart_over]
      exact evaluate_restrictTop h p hi _
    calc (complexValue).hom ((pointInChart v p i hi ≫ transition g hij).appTop
          (AffineSpace.coord (j.opens : Scheme) k))
        = ev ((transition g hij).appTop (AffineSpace.coord (j.opens : Scheme) k)) := rfl
      _ = ((g j.tag i.tag).map (fun x => complexLocalValue R (U j.tag ⊓ U i.tag) x
            (zariskiPoint p (U j.tag ⊓ U i.tag) ⟨j.le_tag hj, i.le_tag hi⟩).1) *ᵥ
            coordinateValue v p i hi) k := by
          rw [transition, linearTransition_coord, RingHom.map_mulVec]
          refine congrFun (congrArg₂ (· *ᵥ ·) ?_ ?_) k
          · ext l m
            exact hmat _ l m
          · funext m
            exact hcoord m
      _ = coordinateValue v p j hj k :=
          (congrFun (coordinateValue_cocycle g v hv p i j hi hj) k).symm
      _ = _ := by rw [pointInChart_coord, CommRingCat.hom_inv_apply]

private lemma pointInChart_glued (hv : IsHolomorphicCocycleSection R U g v)
    (p : RationalPoint ℂ R) (i j : Chart U)
    (hi : p.left (IsLocalRing.closedPoint ℂ) ∈ i.opens)
    (hj : p.left (IsLocalRing.closedPoint ℂ) ∈ j.opens) :
    pointInChart v p i hi ≫ chart hU g hg i = pointInChart v p j hj ≫ chart hU g hg j := by
  let l := i.overlap j
  let li : l ⟶ i := homOfLE (show l.opens ≤ i.opens from inf_le_left)
  let lj : l ⟶ j := homOfLE (show l.opens ≤ j.opens from inf_le_right)
  have hl : p.left (IsLocalRing.closedPoint ℂ) ∈ l.opens := ⟨hi, hj⟩
  rw [← pointInChart_transition g v hv p li hl, ← pointInChart_transition g v hv p lj hl]
  simp only [Category.assoc, transition_chart]

include hU in
private lemma exists_chart_mem (p : RationalPoint ℂ R) :
    ∃ a : ι, p.left (IsLocalRing.closedPoint ℂ) ∈ U a :=
  Opens.mem_iSup.mp (hU.symm ▸ (show p.left (IsLocalRing.closedPoint ℂ) ∈
    (⊤ : R.left.Opens) from trivial))

/-- The section on complex points obtained by gluing the input coordinate vectors. -/
def pointSection (p : RationalPoint ℂ R) : RationalPoint ℂ (totalOver hU g hg) :=
  let ha := exists_chart_mem hU p
  let i := Chart.ofIndex U ha.choose
  Over.homMk (pointInChart v p i ha.choose_spec ≫ chart hU g hg i) (by
    change (pointInChart v p i ha.choose_spec ≫ chart hU g hg i) ≫
      (projection hU g hg ≫ R.hom) = 𝟙 CSpec
    simp only [Category.assoc, chart_projection_assoc, pointInChart_over_assoc,
      pointInOpen_ι_assoc]
    exact Over.w p)

/-- The glued point is computed in any tagged chart containing the base point. -/
lemma pointSection_left (hv : IsHolomorphicCocycleSection R U g v)
    (p : RationalPoint ℂ R) (i : Chart U)
    (hi : p.left (IsLocalRing.closedPoint ℂ) ∈ i.opens) :
    (pointSection hU g hg v p).left = pointInChart v p i hi ≫ chart hU g hg i :=
  pointInChart_glued hU g hg v hv p _ i (exists_chart_mem hU p).choose_spec hi

/-- The glued point lies over the given base point. -/
@[simp]
lemma pointSection_projection (p : RationalPoint ℂ R) :
    pointSection hU g hg v p ≫ projectionOver hU g hg = p := by
  ext1
  dsimp only [pointSection, projectionOver, Over.homMk_left, Over.comp_left]
  simp

private def chartSection (σ : R.left ⟶ totalSpace hU g hg)
    (hσ : σ ≫ projection hU g hg = 𝟙 R.left) (i : Chart U) :
    (i.opens : Scheme) ⟶ 𝔸(κ i.tag; i.opens) :=
  (isPullback_chart hU g hg i).lift (𝟙 _) (i.opens.ι ≫ σ) (by simp [hσ])

private lemma chartSection_chart (σ : R.left ⟶ totalSpace hU g hg)
    (hσ : σ ≫ projection hU g hg = 𝟙 R.left) (i : Chart U) :
    chartSection hU g hg σ hσ i ≫ chart hU g hg i = i.opens.ι ≫ σ :=
  (isPullback_chart hU g hg i).lift_snd _ _ _

/-- The chart coordinates of an algebraic section realizing the prescribed points give the input
holomorphic functions by analytification. -/
theorem exists_regular_of_section (hv : IsHolomorphicCocycleSection R U g v)
    (σ : R.left ⟶ totalSpace hU g hg) (hσ : σ ≫ projection hU g hg = 𝟙 R.left)
    (hpoints : ∀ p : RationalPoint ℂ R, p.left ≫ σ = (pointSection hU g hg v p).left) :
    ∃ w : ∀ a, κ a → Γ(R.left, U a),
      ∀ a k, complexAnalytification R (U a) (w a k) = v a k := by
  let w (a : ι) (k : κ a) : Γ(R.left, U a) :=
    (Chart.ofIndex U a).opens.topIso.hom
      ((chartSection hU g hg σ hσ (Chart.ofIndex U a)).appTop (AffineSpace.coord (U a : Scheme) k))
  refine ⟨w, fun a k => Subtype.ext (funext fun r => ?_)⟩
  let p : RationalPoint ℂ R := (rationalPointEquiv ℂ R).symm r.1
  have hp : p.left (IsLocalRing.closedPoint ℂ) ∈ (Chart.ofIndex U a).opens := r.2
  have hr : zariskiPoint p (U a) r.2 = r := Subtype.ext (Equiv.apply_symm_apply _ _)
  have hx : pointInOpen p (Chart.ofIndex U a).opens hp ≫
      chartSection hU g hg σ hσ (Chart.ofIndex U a) = pointInChart v p (Chart.ofIndex U a) hp := by
    rw [← cancel_mono (chart hU g hg (Chart.ofIndex U a)), Category.assoc, chartSection_chart,
      pointInOpen_ι_assoc, hpoints p, pointSection_left hU g hg v hv p (Chart.ofIndex U a) hp]
  have hrestr : restrictTop (le_rfl : (Chart.ofIndex U a).opens ≤ (Chart.ofIndex U a).opens) =
      (Chart.ofIndex U a).opens.topIso.inv := by
    simp [restrictTop]
  rw [complexAnalytification_apply, ← hr]
  refine (evaluate_restrictTop (W := (Chart.ofIndex U a).opens) le_rfl p hp (w a k)).symm.trans ?_
  rw [hrestr]
  dsimp only [w]
  rw [CommRingCat.inv_hom_apply]
  refine (congrArg (fun f : CSpec ⟶ 𝔸(κ (Chart.ofIndex U a).tag; (Chart.ofIndex U a).opens) =>
    (complexValue).hom (f.appTop (AffineSpace.coord ((Chart.ofIndex U a).opens : Scheme) k)))
      hx).trans ?_
  dsimp only
  rw [pointInChart_coord, CommRingCat.hom_inv_apply]
  rfl

end Langlands.Cohomology.ArtinComparison.CocycleAffineBundle
