import Langlands.Representation.Aubert.General.RationalAubertSupportIso
import Langlands.Representation.Aubert.General.BlockComparison
import Langlands.Representation.Aubert.General.RationalCuspidalSeriesExistenceProof

/-! # The Aubert comparison on the full rank subcategories -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open scoped Classical
universe uG uI uV uC vC

namespace Langlands.SmoothRep

/-- Restrict a finite decomposition to a collection of components. The
restriction is tested by vanishing of maps from the remaining components. -/
def glueSelectedBlockIsos {G : Type uG} [Group G] [TopologicalSpace G]
    {I : Type uI} [Fintype I] [DecidableEq I]
    {P : I → ObjectProperty (SmoothRep.{0,uG,uV} ℂ G)} (hP : Renard.IsCategoryDecomposition P)
    {C : Type uC} [Category.{vC} C] [Preadditive C]
    (F D : SmoothRep.{0,uG,uV} ℂ G ⥤ C) [F.Additive] [D.Additive]
    (Q : ObjectProperty (SmoothRep.{0,uG,uV} ℂ G)) (s : I → Prop)
    (a : ∀ i, s i → ((P i).ι ⋙ F ≅ (P i).ι ⋙ D))
    (hz : ∀ i, ¬s i → ∀ Y, P i Y → ∀ X, Q X → ∀ f : Y ⟶ X, f = 0) :
    Q.ι ⋙ F ≅ Q.ι ⋙ D := by
  have h0 (X : Q.FullSubcategory) (i : I) (hi : ¬s i) : 𝟙 (blockObject hP i X.obj) = 0 := by
    rw [← blockIn_proj hP i X.obj, hz i hi _ (blockObject_mem hP i X.obj) _ X.property (blockIn hP i X.obj),
      Limits.zero_comp]
  let emptyIso (X : Q.FullSubcategory) (i : I) (hi : ¬s i) :
      F.obj (blockObject hP i X.obj) ≅ D.obj (blockObject hP i X.obj) :=
    { hom := 0
      inv := 0
      hom_inv_id := by rw [Limits.zero_comp, ← F.map_id, h0 X i hi, F.map_zero]
      inv_hom_id := by rw [Limits.zero_comp, ← D.map_id, h0 X i hi, D.map_zero] }
  refine glueBlockIsos hP F D Q (fun X i => if hi : s i then
    (a i hi).app ⟨_, blockObject_mem hP i X.obj⟩ else emptyIso X i hi) ?_
  intro X Y f i
  by_cases hi : s i
  · rw [dite_eq_left hi, dite_eq_left hi]
    exact (a i hi).hom.naturality (ObjectProperty.homMk
      (X := ⟨_, blockObject_mem hP i X.obj⟩) (Y := ⟨_, blockObject_mem hP i Y.obj⟩)
      ((blockFunctor hP i).map f.hom))
  · rw [dite_eq_right hi, dite_eq_right hi]
    simp only [emptyIso, Limits.zero_comp]
    exact Limits.comp_zero

end Langlands.SmoothRep

universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

local notation "roots" => relativeRootSystem k G hG T i hi
local notation "normCmp" => canonicalPointNormalizerComparison hG i hi
local notation "centCmp" => canonicalPointCentralizerComparison hG i hi
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "closedM" => canonicalStandardLevi_isClosed i ν
local notation "decP" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "decL" => isSemidirectDecomposition_in_levi i ν standardLeviIntersection hG hi hν
local notation "modU" => standardUnipotent_isUnimodular i ν closedU
  (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
    i ν standardCocharacter hG hi hν)
local notation "monoP" => standardParabolic_monotone i ν standardParabolicOrder hG hi hν
local notation "antiU" => standardUnipotent_antitone i ν standardParabolicOrder hG hi hν

/-- Membership in the cuspidal series at the standard Levi with simple roots `I`. -/
abbrev rationalAubertSeries (I : Finset (aubertRoots hG i ν)) (X : aubertReps.{u,v} hG) : Prop := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  exact IsInCuspidalSeries.{u,u,max (u+1) v} (parabolic i ν) (levi i ν) (unipotent i ν)
    decP closedU I (closedM I) (decL I) X

/-- The rank subcategory `Rep(G)_t`, described through all irreducible subquotients. -/
def rationalAubertRank (t : ℕ) : ObjectProperty (aubertReps.{u,v} hG) :=
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  fun X => ∀ π : aubertReps.{u,v} hG, π.IsIrreducible → SmoothRep.IsSubquotient π X →
    ∃ I : Finset (aubertRoots hG i ν), I.card = t ∧ rationalAubertSeries hG i ν hi hν I π

theorem rationalAubertSeries_exists (X : aubertReps.{u,v} hG) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    X.IsIrreducible → ∃ I, rationalAubertSeries hG i ν hi hν I X := by
  intro hX
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  exact rationalCuspidalSeriesExistence.{u,v} k G hG T i hi ν hν standardCocharacter
    standardLeviIntersection roots closedU closedM X hX

theorem rationalAubertSeries_support (I : Finset (aubertRoots hG i ν)) {X : aubertReps.{u,v} hG}
    (hX : rationalAubertSeries hG i ν hi hν I X) : rationalAubertSupport hG i ν hi hν I X := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  exact IsInCuspidalSeries.isInSupportCategory (rootAssociation_one i ν normCmp centCmp I) hX

theorem rationalAubertSupport_hom_zero (I : Finset (aubertRoots hG i ν)) (t : ℕ) (hne : I.card ≠ t)
    (Y : aubertReps.{u,v} hG) (hY : rationalAubertSupport hG i ν hi hν I Y)
    (X : aubertReps.{u,v} hG) (hX : rationalAubertRank hG i ν hi hν t X) (f : Y ⟶ X) : f = 0 := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  refine SmoothRep.hom_eq_zero_of_no_common_irreducibleSubquotient ?_ f
  intro π hπ hπY hπX
  obtain ⟨J, ht, hJ'⟩ := hX π hπ hπX
  have hI := IsInSupportCategory.of_isSubquotient hY hπY
  have hJ := rationalAubertSeries_support hG i ν hi hν J hJ'
  apply hne
  refine (aubertAssociation_card hG i ν hi I J ?_).trans ht
  exact exists_isAssociate_of_isInSupportCategory
    (rationalCuspidalSupportAssociation.{u,v} k G hG T i hi ν hν standardCocharacter
      standardLeviIntersection roots normCmp centCmp closedU closedM)
    (fun _ _ _ hn hij σ hσ => isLeviCuspidal_conjugation i ν hG hi hν standardCocharacter
      standardLeviIntersection roots normCmp centCmp closedU closedM hn hij σ hσ)
    (fun _ _ _ hij => rootAssociation_inv i ν normCmp centCmp hij)
    (fun _ _ _ _ _ hik hkj => rootAssociation_mul i ν normCmp centCmp hik hkj) hπ hI hJ

variable [LinearOrder (aubertRoots hG i ν)]

open StandardComplex

/-- The terminal quotient functor in removed-root degree `r - t`. -/
def rationalAubertRankFunctor (t : ℕ) : aubertReps.{u,v} hG ⥤ aubertReps.{u,v} hG := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  exact Complex.terminalFunctor.{u,u,max (u+1) v}
    (removedFamily (parabolic i ν)) (removedFamily (levi i ν)) (removedFamily (unipotent i ν))
    (fun s => decP (removedFamily id s)) (fun s => closedU (removedFamily id s))
    (fun s => modU (removedFamily id s)) (removedFamily_antitone monoP) (removedFamily_monotone antiU)
    (Fintype.card (SimpleRoot i ν) - t)

instance rationalAubertRankFunctor_additive (t : ℕ) :
    (rationalAubertRankFunctor.{u,v} hG i ν hi hν t).Additive := by
  unfold rationalAubertRankFunctor
  infer_instance

theorem sharpFunctor_eq_rank (I : Finset (aubertRoots hG i ν)) :
    canonicalRationalSharpFunctor.{u,v} hG i ν hi hν I =
      rationalAubertRankFunctor.{u,v} hG i ν hi hν I.card := rfl

/-- The comparison on the whole rank category, allowing distinct association classes. -/
def rationalAubertRankIso (t : ℕ) :
    (rationalAubertRank.{u,v} hG i ν hi hν t).ι ⋙ rationalAubertFunctor hG i ν hi hν ≅
      (rationalAubertRank.{u,v} hG i ν hi hν t).ι ⋙ rationalAubertRankFunctor hG i ν hi hν t := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  refine SmoothRep.glueSelectedBlockIsos (rationalAubertDecomposition.{u,v} hG i ν hi hν)
    (rationalAubertFunctor.{u,v} hG i ν hi hν) (rationalAubertRankFunctor.{u,v} hG i ν hi hν t)
    (rationalAubertRank.{u,v} hG i ν hi hν t) (fun q => q.out.card = t) ?_
    (fun q => rationalAubertSupport_hom_zero hG i ν hi hν q.out t)
  intro q hq
  rw [← hq, ← sharpFunctor_eq_rank]
  exact rationalAubertSupportIso hG i ν hi hν q.out

end Langlands.Aubert.General.RationalPointFamily
