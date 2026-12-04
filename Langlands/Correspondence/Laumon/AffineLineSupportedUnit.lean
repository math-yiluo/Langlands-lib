import Langlands.Correspondence.Laumon.RelativeAffineLine
import Langlands.Correspondence.Laumon.SupportedClassSectionDetection

/-!
# Supported classes and multiplication by a unit

On the relative affine line over the punctured line, the coordinate and
its product by the universal unit have the same zero section. Their
supported pullbacks agree on the slice where the unit is one. Detection
on this slice proves equality on the whole relative affine line.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable {k : Type u} [Field k]

local notation "n" => ULift (Fin 1)
local notation "K" => Spec (CommRingCat.of k)
local notation "A" => relativeAffineLine (point k)
local notation "o" => relativeLineZero (point k)
private abbrev lineCoordinate (S : Over K) : Γ((relativeAffineLine S).left, ⊤) :=
  AffineSpace.lineCoord S.left

private lemma relativeLineMap_appTop_lineCoordinate {S U : Over K} (f : S ⟶ U) :
    (relativeLineMap f).left.appTop (lineCoordinate U) = lineCoordinate S :=
  AffineSpace.map_appTop_coord f.left _

local notation "c" => lineCoordinate (point k)

private lemma affineLineFunction_lineCoordinate (U : Over K) (a : Γ(U.left, ⊤)) :
    (affineLineFunction U a).left.appTop c = a :=
  affineLineFunction_coord U a

private lemma affineLine_irreducible : IrreducibleSpace (A).left :=
  let e := Scheme.homeoOfIso (AffineSpace.SpecIso n (.of k))
  e.symm.surjective.irreducibleSpace e.symm.continuous

private abbrev unitOpen : (A).left.Opens := (A).left.basicOpen c
private abbrev unitLine : Over K := opensOver (unitOpen (k := k))
private abbrev unitLineι : unitLine (k := k) ⟶ A := opensOverι (unitOpen (k := k))
private abbrev unitCoord : Γ((unitLine (k := k)).left, ⊤) := (unitLineι (k := k)).left.appTop c

private lemma isUnit_unitCoord : IsUnit (unitCoord (k := k)) :=
  (A).left.isUnit_ι_appTop_basicOpen c

private def unitLineLift (U : Over K) (b : Γ(U.left, ⊤)) (hb : IsUnit b) :
    U ⟶ unitLine (k := k) :=
  opensOverLift (unitOpen (k := k)) (affineLineFunction U b) (by
    rintro _ ⟨x, rfl⟩
    change x ∈ (affineLineFunction U b).left ⁻¹ᵁ (A).left.basicOpen c
    rw [Scheme.preimage_basicOpen_top, affineLineFunction_lineCoordinate,
      U.left.basicOpen_of_isUnit hb]
    exact trivial)

private lemma unitLineLift_coord (U : Over K) (b : Γ(U.left, ⊤)) (hb : IsUnit b) :
    (unitLineLift U b hb).left.appTop (unitCoord (k := k)) = b := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left]
  have h : unitLineLift U b hb ≫ unitLineι = affineLineFunction U b := opensOverLift_ι _ _ _
  rw [h, affineLineFunction_lineCoordinate]

private abbrev lineOverUnit : Over K := relativeAffineLine (unitLine (k := k))
private abbrev unitProjection : lineOverUnit (k := k) ⟶ A :=
  relativeLineMap (toPoint (unitLine (k := k)))

private def scaling : lineOverUnit (k := k) ⟶ A :=
  let q : lineOverUnit (k := k) ⟶ unitLine := relativeLineProj unitLine
  affineLineFunction (lineOverUnit (k := k))
    (q.left.appTop unitCoord * lineCoordinate unitLine)

private lemma isPullback_scaling :
    IsPullback (toPoint (unitLine (k := k))) (relativeLineZero unitLine) o scaling := by
  have : IsAffine (A).left := inferInstanceAs (IsAffine 𝔸(n; K))
  have : IsAffine (unitLine (k := k)).left := (isAffineOpen_top (A).left).basicOpen c
  have : IsAffine (lineOverUnit (k := k)).left :=
    inferInstanceAs (IsAffine (𝔸(n; (unitLine (k := k)).left)))
  have : IsClosedImmersion (relativeLineZero (unitLine (k := k))).left :=
    AffineSpace.isClosedImmersion_zeroSection n (unitLine (k := k)).left
  apply isPullback_affineLineFunction_of_ideal
  change (AffineSpace.zeroSection n (unitLine (k := k)).left).ker.ideal
    ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {((relativeLineProj unitLine).left.appTop unitCoord *
      lineCoordinate unitLine)}
  rw [Scheme.Hom.ideal_top_ker_zeroSection, AffineSpace.range_coord_line,
    Ideal.span_singleton_mul_left_unit
      ((isUnit_unitCoord (k := k)).map (relativeLineProj unitLine).left.appTop.hom)]
  rfl

variable (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" W "]" => Dᵇc(Over.left W)⟦Λ⟧
local notation "L[" g "]" => boundedConstructibleUpperStar Λ ℓ g
local notation "R[" g "]" => boundedConstructibleLowerShriek ℓ g
local notation "E[" g "]" => boundedConstructibleUpperShriek ℓ g
local notation "unit(" W ")" => (𝟙_ D[W])

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private lemma scaling_eq_projection
    (T : Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (e : unit(point k) ≅ E[o].obj (L[toPoint A].obj T))
    (z : R[o].obj unit(point k) ⟶ L[toPoint A].obj T) :
    supportedClassPullbackFromPoint ℓ T (isPullback_relativeLineZero
        (toPoint (unitLine (k := k)))) z =
      supportedClassPullbackFromPoint ℓ T (isPullback_scaling (k := k)) z := by
  have ht : unitLineLift (point k) 1 isUnit_one ≫ toPoint (unitLine (k := k)) = 𝟙 (point k) :=
    toPoint_ext _ _
  have hs : relativeLineMap (unitLineLift (point k) 1 isUnit_one) ≫ unitProjection = 𝟙 A := by
    rw [relativeLineMap_comp, ht, relativeLineMap_id]
  have hs' : relativeLineMap (unitLineLift (point k) 1 isUnit_one) ≫ scaling = 𝟙 A := by
    apply affineLine_hom_ext
    rw [scaling, affineLineFunction_comp, affineLineFunction_coord, map_mul]
    have hq : (relativeLineMap (unitLineLift (point k) 1 isUnit_one)).left.appTop
        ((relativeLineProj (unitLine (k := k))).left.appTop unitCoord) = 1 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left,
        relativeLineMap_proj, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        unitLineLift_coord, map_one]
    rw [hq, one_mul, relativeLineMap_appTop_lineCoordinate]
    rfl
  have : Smooth (toPoint (unitLine (k := k))).left := by
    rw [toPoint_left]
    change Smooth ((unitOpen (k := k)).ι ≫ (𝔸(n; K) ↘ K) ≫ 𝟙 K)
    infer_instance
  have : Smooth (unitProjection (k := k)).left :=
    MorphismProperty.of_isPullback
      (isPullback_relativeLineProj (toPoint (unitLine (k := k)))).overLeft.flip inferInstance
  have : IrreducibleSpace (A).left := affineLine_irreducible
  have : PreirreducibleSpace (unitLine (k := k)).left :=
    (unitLineι (k := k)).left.isOpenEmbedding.preirreducibleSpace
  have : IsClosedImmersion (relativeLineZero (unitLine (k := k))).left :=
    AffineSpace.isClosedImmersion_zeroSection n _
  have : IsClosedImmersion (o).left := AffineSpace.isClosedImmersion_zeroSection n _
  have : Nonempty (point k).left := inferInstanceAs (Nonempty (Spec (CommRingCat.of k)))
  exact supportedClassPullbackFromPoint_eq_of_section ℓ
    (isPullback_relativeLineZero (toPoint (unitLine (k := k)))) isPullback_scaling
    (isPullback_relativeLineZero (unitLineLift (point k) 1 isUnit_one)) ht hs hs' T e z

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Multiplication of a function by a global unit preserves the supported
pullback of a class of the origin with coefficients from the field. -/
theorem supportedClassPullbackFromPoint_mul_isUnit {U B : Over K}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
    [LocallyOfFiniteType B.hom] [QuasiCompact B.hom] [IsSeparated B.hom]
    {i : B ⟶ U} {a b : Γ(U.left, ⊤)} (hb : IsUnit b)
    (sqa : IsPullback (toPoint B) i o (affineLineFunction U a))
    (sqb : IsPullback (toPoint B) i o (affineLineFunction U (b * a)))
    (T : Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (e : unit(point k) ≅ E[o].obj (L[toPoint A].obj T))
    (z : R[o].obj unit(point k) ⟶ L[toPoint A].obj T) :
    supportedClassPullbackFromPoint ℓ T sqa z = supportedClassPullbackFromPoint ℓ T sqb z := by
  let w : U ⟶ lineOverUnit (k := k) :=
    Over.homMk (AffineSpace.homOfVector (unitLineLift U b hb).left (fun _ : n ↦ a)) (by
      change AffineSpace.homOfVector _ _ ≫ (_ ≫ (unitLine (k := k)).hom) = U.hom
      rw [← Category.assoc, AffineSpace.homOfVector_over, Over.w (unitLineLift U b hb)])
  have hwq : w ≫ relativeLineProj unitLine = unitLineLift U b hb := by
    ext1
    exact AffineSpace.homOfVector_over _ _
  have hwa : w.left.appTop (lineCoordinate (unitLine (k := k))) = a :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have hwp : w ≫ unitProjection = affineLineFunction U a := by
    apply affineLine_hom_ext
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affineLineFunction_coord]
    change w.left.appTop ((relativeLineMap (toPoint (unitLine (k := k)))).left.appTop c) = a
    rw [relativeLineMap_appTop_lineCoordinate]
    exact hwa
  have hwm : w ≫ scaling = affineLineFunction U (b * a) := by
    rw [scaling, affineLineFunction_comp, map_mul]
    have hwu : w.left.appTop
        ((relativeLineProj (unitLine (k := k))).left.appTop unitCoord) = b := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, hwq]
      exact unitLineLift_coord U b hb
    rw [hwu, hwa]
  have sqOuter : IsPullback ((i ≫ unitLineLift U b hb) ≫ toPoint (unitLine (k := k))) i o
      (w ≫ unitProjection) := by
    rw [hwp, comp_toPoint]
    exact sqa
  have hw : (i ≫ unitLineLift U b hb) ≫ relativeLineZero unitLine = i ≫ w := by
    apply (isPullback_relativeLineProj (toPoint (unitLine (k := k)))).hom_ext
    · calc
        _ = ((i ≫ unitLineLift U b hb) ≫ toPoint (unitLine (k := k))) ≫ o := by
          simp only [Category.assoc, relativeLineZero_map]
        _ = toPoint B ≫ o := by rw [comp_toPoint]
        _ = i ≫ affineLineFunction U a := sqa.w
        _ = _ := by rw [← hwp, Category.assoc]
    · simp only [Category.assoc, relativeLineZero_proj, Category.comp_id, hwq]
  let sqW := sqOuter.of_right hw (isPullback_relativeLineZero (toPoint (unitLine (k := k))))
  have hbase := congrArg (supportedClassPullbackFromPoint ℓ T sqW)
    (scaling_eq_projection ℓ T e z)
  rw [supportedClassPullbackFromPoint_paste, supportedClassPullbackFromPoint_paste] at hbase
  exact (supportedClassPullbackFromPoint_congr ℓ T _ _ (comp_toPoint _) hwp z).symm.trans
    (hbase.trans (supportedClassPullbackFromPoint_congr ℓ T _ _ (comp_toPoint _) hwm z))

end AlgebraicGeometry.ProEtale.CondensedRing
