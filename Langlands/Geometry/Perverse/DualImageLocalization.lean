import Langlands.Geometry.Perverse.RealizationPairing
import Langlands.Geometry.Perverse.ArithmeticMixedProof
import Mathlib.CategoryTheory.Triangulated.Opposite.Subcategory
import WeilConjectures.WeilSheaf.LowerShriekFunctoriality

/-! # Localization of the essential image condition for duals -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor CategoryTheory.Pretriangulated.Opposite

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local instance (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] :
    LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
local instance (X : Over (Spec (.of k))) [QuasiCompact X.hom] :
    QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
local instance (X : Over (Spec (.of k))) [IsSeparated X.hom] :
    IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›

section
variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]

/-- A Weil complex whose Verdier dual comes from an arithmetic complex. -/
def dualLifts : ObjectProperty (WeilComplex k ℓ X.left) :=
  fun M ↦ (weilRealization k ℓ X).essImage (weilDual M)

instance dualLifts.closed : (dualLifts ℓ X).IsClosedUnderIsomorphisms := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ)
    (X.left ↘ Spec (.of k))
  exact inferInstanceAs
    (((weilRealization k ℓ X).essImage.inverseImage
      (WeilComplex.verdierDual k ℓ X.left)).unop.IsClosedUnderIsomorphisms)

instance dualLifts.triangulated : (dualLifts ℓ X).IsTriangulated := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ)
    (X.left ↘ Spec (.of k))
  obtain ⟨_, _⟩ := weilRealizationFullyFaithful k ℓ X
  obtain ⟨_, _⟩ := weilRealization_triangulated ℓ X
  obtain ⟨_, _⟩ := WeilComplex.exists_commShift_isTriangulated_verdierDual k ℓ X.left
  exact inferInstanceAs
    (((weilRealization k ℓ X).essImage.inverseImage
      (WeilComplex.verdierDual k ℓ X.left)).unop.IsTriangulated)

/-- The arithmetic complexes whose realized dual has an arithmetic model. -/
def hasDualModel : ObjectProperty (Db ℓ X.left) :=
  (dualLifts ℓ X).inverseImage (weilRealization k ℓ X)

instance hasDualModel.closed : (hasDualModel ℓ X).IsClosedUnderIsomorphisms := by
  unfold hasDualModel
  infer_instance

instance hasDualModel.triangulated : (hasDualModel ℓ X).IsTriangulated := by
  obtain ⟨_, _⟩ := weilRealization_triangulated ℓ X
  unfold hasDualModel
  infer_instance

end

variable {ℓ} {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option maxHeartbeats 1400000 in
private lemma dualLifts.shriek (f : X ⟶ Y) [LocallyOfFiniteType f.left]
    [QuasiCompact f.left] [IsSeparated f.left] {M : WeilComplex k ℓ X.left}
    (h : dualLifts ℓ X M) :
    dualLifts ℓ Y ((WeilComplex.derivedLowerShriek k ℓ f.left).obj M) := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ)
    (X.left ↘ Spec (.of k))
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ)
    (Y.left ↘ Spec (.of k))
  obtain ⟨K, ⟨e⟩⟩ := h
  let r : PushStable ℓ f.left := boundedConstructible_rightDerivedLowerStar_obj ℓ f
  obtain ⟨v⟩ := WeilComplex.nonempty_verdierDual_derivedLowerShriek_iso f.left M
  exact ⟨(push ℓ f.left r).obj K, ⟨(realizationPushIso f r).app K ≪≫
    (WeilComplex.derivedLowerStar f.left).mapIso e ≪≫ v.symm⟩⟩

private lemma dualLifts.proper (i : X ⟶ Y) [IsProper i.left]
    {M : WeilComplex k ℓ X.left} (h : dualLifts ℓ X M) :
    dualLifts ℓ Y ((WeilComplex.derivedLowerStar i.left).obj M) :=
  (dualLifts ℓ Y).prop_of_iso
    (WeilComplex.derivedLowerShriekObjIsoDerivedLowerStar i.left M) (h.shriek i)

lemma hasDualModel.push (i : X ⟶ Y) [IsClosedImmersion i.left] (r : PushStable ℓ i.left)
    {K : Db ℓ X.left} (h : hasDualModel ℓ X K) :
    hasDualModel ℓ Y ((Perverse.push ℓ i.left r).obj K) :=
  (dualLifts ℓ Y).prop_of_iso ((realizationPushIso i r).symm.app K)
    (dualLifts.proper i (M := (weilRealization k ℓ X).obj K) h)

set_option maxHeartbeats 1600000 in
lemma hasDualModel.openClosed {Z : Over (Spec (.of k))}
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (j : X ⟶ Y) [IsOpenImmersion j.left] [QuasiCompact j.left] (i : Z ⟶ Y)
    [IsClosedImmersion i.left] (hc : IsCompl (Set.range j.left.base) (Set.range i.left.base))
    (K : Db ℓ Y.left) (hu : hasDualModel ℓ X ((pull ℓ j.left).obj K))
    (hz : hasDualModel ℓ Z ((pull ℓ i.left).obj K)) : hasDualModel ℓ Y K := by
  let P := dualLifts ℓ Y
  obtain ⟨T, ht, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := WeilComplex.exists_distTriang_openClosed
    j.left i.left hc ((weilRealization k ℓ Y).obj K)
  refine P.prop_of_iso b (P.ext_of_isTriangulatedClosed₂ T ht
    (P.prop_of_iso a.symm ?_) (P.prop_of_iso c.symm ?_))
  · exact dualLifts.shriek j
      ((dualLifts ℓ X).prop_of_iso ((weilRealizationUpperStarIso ℓ j).app K) hu)
  · exact dualLifts.proper i
      ((dualLifts ℓ Z).prop_of_iso ((weilRealizationUpperStarIso ℓ i).app K) hz)

end Langlands.Geometry.Perverse.WeightAmplification
