import Langlands.Representation.Aubert.Connected.FamilyAdjunction
import Langlands.Representation.Aubert.General.RationalRankDetection
import Langlands.Representation.Aubert.General.RationalAssociatedOppositeJacquetTransport
import Langlands.Group.RelativeWeylAssociatedSubsetEquiv
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-! # Joint detection and presentations by normalized inductions -/

noncomputable section
open scoped Classical CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
universe u v
open CategoryTheory AlgebraicGeometry

namespace Langlands.Aubert.General.RationalPointFamily.Connected
open GroupScheme SmoothRep Twisted FaceStage
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
open CategoryTheory.Limits Group.RelativeWeylIndexing

/-- For an exact family out of an abelian category, test the image of the difference. -/
theorem faithfulPiOfDetectsZero {J : Type*} {C : Type*} [Category* C] [Abelian C]
    {B : J → Type*} [∀ j, Category* (B j)] [∀ j, Abelian (B j)]
    (F : ∀ j, C ⥤ B j) [∀ j, (F j).IsLeftAdjoint] [∀ j, (F j).IsRightAdjoint]
    (detect : ∀ X, (∀ j, IsZero ((F j).obj X)) → IsZero X) : (Functor.pi' F).Faithful where
  map_injective {X Y f g} h := by
    apply sub_eq_zero.mp
    apply eq_zero_of_image_eq_zero
    apply IsZero.eq_zero_of_src
    apply detect
    intro j
    let R := F j
    have hfg : R.map f = R.map g := congrFun h j
    have : R.Additive := R.additive_of_preserves_binary_products
    apply IsZero.of_mono_eq_zero (R.map (image.ι (f - g)))
    apply zero_of_epi_comp (R.map (factorThruImage (f - g)))
    rw [← R.map_comp, image.fac, R.map_sub, hfg, sub_self]

variable [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (t : ℕ)

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

local notation "roots" => relativeRootSystem k G hG T i hi
local notation "normCmp" => canonicalPointNormalizerComparison hG i hi
local notation "centCmp" => canonicalPointCentralizerComparison hG i hi
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν

private theorem carrier_zero {H : Type u} [Group H] [TopologicalSpace H]
    {P : ObjectProperty (SmoothRep.{0,u,v} ℂ H)} (X : P.FullSubcategory) (h : IsZero X) :
    Subsingleton X.obj := by
  apply (SmoothRep.isZero_iff_subsingleton _).mp
  apply (IsZero.iff_id_eq_zero _).mpr
  exact congrArg P.ι.map (h.eq_of_src _ (ObjectProperty.homMk 0))

/-- Vanishing of every rank-`t` standard Jacquet module detects zero. -/
theorem jacquet_detects_zero (X : Rank.{u,v} hG i ν hi hν t)
    (h : ∀ K, IsZero ((jacquet.{u,v} hG i ν hi hν t K).obj X)) : IsZero X := by
  apply IsZero.of_full_of_faithful_of_isZero (rationalFiniteRank.{u,v} hG i ν hi hν t).ι
  apply (SmoothRep.isZero_iff_subsingleton _).mpr
  apply rationalAubertRank_zero.{u,v} hG i ν hi hν t X.obj X.property.2
  intro K hk
  let := (aubertLeviScheme_isConnectedReductive hG i ν hi hν K).isAffineHom
  exact carrier_zero _ (h ⟨K, hk⟩)

/-- The associated-subset involution transfers joint detection to opposite parabolics. -/
theorem oppositeJacquet_detects_zero (X : Rank.{u,v} hG i ν hi hν t)
    (h : ∀ K, IsZero ((oppositeJacquet.{u,v} hG i ν hi hν t K).obj X)) : IsZero X := by
  apply IsZero.of_full_of_faithful_of_isZero (rationalFiniteRank.{u,v} hG i ν hi hν t).ι
  apply (SmoothRep.isZero_iff_subsingleton _).mpr
  apply rationalAubertRank_zero.{u,v} hG i ν hi hν t X.obj X.property.2
  let := hi.isSplitSubtorus.mono
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let := canonicalWeylFintype hG i hi ν hν
  let cs := canonicalCoxeterSystem hG i hi ν hν
  intro K hk
  let J := associatedSubset cs K
  have hj : J.card = t := (card_associatedSubsetEquiv cs K).trans hk
  have hK : associatedSubset cs J = K := associatedSubset_involutive cs K
  let ζ := standardCocharacterForDuality i ν standardCocharacter hG hi hν J
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (longestRep cs J)
  have he := associatedOppositeJacquet_subsingleton_iff.{u,max (u+1) v}
    i ν normCmp centCmp cs (canonicalRootLengthComparison hG i hi ν hν)
    (canonicalPositiveSimpleReflectionComparison hG i hi ν hν)
    (canonicalMinimalityLengthCriterion hG i hi ν hν) (canonicalAssociatedSubsetLaws hG i hi ν hν)
    hG hi hν roots standardCocharacter closedU J n hn ζ.val ζ.property X.obj
  let := (aubertLeviScheme_isConnectedReductive hG i ν hi hν J).isAffineHom
  rw [← hK]
  exact he.mp (carrier_zero _ (h ⟨J, hj⟩))

instance jacquetFamily_faithful : (jacquetFamily.{u,v} hG i ν hi hν t).Faithful :=
  faithfulPiOfDetectsZero (B := LeviRank.{u,v} hG i ν hi hν t) (jacquet.{u,v} hG i ν hi hν t)
    (jacquet_detects_zero.{u,v} hG i ν hi hν t)

theorem jacquetFamily_conservative :
    (jacquetFamily.{u,v} hG i ν hi hν t).ReflectsIsomorphisms := inferInstance

/-- The counit presents each object by the sum of normalized inductions. -/
def oppositeSecondSumPresentation (X : Rank.{u,v} hG i ν hi hν t) :
    RegularEpi ((oppositeSecondSum.{u,v} hG i ν hi hν t).counit.app X) :=
  regularEpiOfEpi _

instance oppositeJacquetFamily_faithful : (oppositeJacquetFamily.{u,v} hG i ν hi hν t).Faithful :=
  faithfulPiOfDetectsZero (B := LeviRank.{u,v} hG i ν hi hν t) (oppositeJacquet.{u,v} hG i ν hi hν t)
    (oppositeJacquet_detects_zero.{u,v} hG i ν hi hν t)

theorem oppositeJacquetFamily_conservative :
    (oppositeJacquetFamily.{u,v} hG i ν hi hν t).ReflectsIsomorphisms := inferInstance

/-- The counit presents each object by the sum of normalized inductions. -/
def secondSumPresentation (X : Rank.{u,v} hG i ν hi hν t) :
    RegularEpi ((secondSum.{u,v} hG i ν hi hν t).counit.app X) :=
  regularEpiOfEpi _

end Langlands.Aubert.General.RationalPointFamily.Connected
