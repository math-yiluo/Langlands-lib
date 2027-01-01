import Langlands.Representation.Aubert.Twisted.RankEquivalence
import Langlands.Representation.Aubert.General.RationalFixedLeviComparisonProof
import Langlands.Representation.Aubert.General.RationalEndpoint

/-! # Normalization of the Aubert action in full cuspidal rank -/

noncomputable section
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry
universe u v

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme StandardComplex Twisted
open Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  [LinearOrder (SimpleRoot i ν)] [ft : Fintype (SimpleRoot i ν)]
  (t : ℕ)

/-- The terminal projection of the augmentation, inverted in degree zero. -/
def rationalCuspidalTerminalIso (ht : Fintype.card (SimpleRoot i ν) = t) :
    rationalAubertRankFunctor.{u,v} hG i ν hi hν t ≅ 𝟭 _ := by
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let s := simpleRelativeRootFintype i (relativeRootSystem k G hG T i hi) hi.isSplitSubtorus.1 ν
  have hcard : @Fintype.card (SimpleRoot i ν) s = t := by
    rw [Subsingleton.elim s ft]
    exact ht
  letI := s
  unfold rationalAubertRankFunctor
  refine Complex.terminalIsoOfDegreeEqZero.{u,u,max (u+1) v} _ _ _ _ _ _ _ _ ?_ ?_ _
    (Nat.sub_eq_zero_of_le hcard.le)
  · change parabolic i ν (Finset.univ \ ∅) = ⊤
    rw [Finset.sdiff_empty]
    exact parabolic_univ_eq_top i ν standardCocharacter hG hi hν
  · change unipotent i ν (Finset.univ \ ∅) = ⊥
    rw [Finset.sdiff_empty]
    exact unipotent_univ_eq_bot i ν

/-- Restrict the degree-zero identification to the finite rank category. -/
def rationalCuspidalRankIso (ht : Fintype.card (SimpleRoot i ν) = t) :
    rationalRankAction.{u,v} hG i ν hi hν t ≅ 𝟭 _ :=
  let c := rationalCuspidalTerminalIso.{u,v} hG i ν hi hν t ht
  NatIso.ofComponents (fun X => (rationalFiniteRank.{u,v} hG i ν hi hν t).isoMk (c.app X.obj)) (fun f =>
    ObjectProperty.hom_ext _ (c.hom.naturality f.hom))

/-- Normalize the assembled Aubert action by the same augmentation. -/
def rationalCuspidalAubertIso (ht : Fintype.card (SimpleRoot i ν) = t) :
    (onProperty (rationalAubertFunctor.{u,v} hG i ν hi hν) _
      (rationalAubertFunctor_finiteRank.{u,v} hG i ν hi hν t)) ≅ 𝟭 _ := by
  let c := rationalAubertRankIso.{u,v} hG i ν hi hν t
  let r : (rationalFiniteRank.{u,v} hG i ν hi hν t) ≤ rationalAubertRank.{u,v} hG i ν hi hν t :=
    fun _ h => h.2
  let a := Functor.isoWhiskerLeft (ObjectProperty.ιOfLE r) c
  refine Iso.trans ?_ (rationalCuspidalRankIso.{u,v} hG i ν hi hν t ht)
  exact NatIso.ofComponents (fun X => (rationalFiniteRank.{u,v} hG i ν hi hν t).isoMk (a.app X)) (fun f =>
    ObjectProperty.hom_ext _ (a.hom.naturality f))

/-- The normalized comparison to the dual conjugate. For the smooth
contragredient the middle arrow is evaluation in the smooth bidual. -/
def rationalCuspidalDualIso (ht : Fintype.card (SimpleRoot i ν) = t)
    (e : (rationalFiniteRank.{u,v} hG i ν hi hν t).FullSubcategory ≌
      (rationalFiniteRank.{u,v} hG i ν hi hν t).FullSubcategoryᵒᵖ) :
    (onProperty (rationalAubertFunctor.{u,v} hG i ν hi hν) _
      (rationalAubertFunctor_finiteRank.{u,v} hG i ν hi hν t)) ≅
    e.functor ⋙ (onProperty (rationalAubertFunctor.{u,v} hG i ν hi hν) _
      (rationalAubertFunctor_finiteRank.{u,v} hG i ν hi hν t)).op ⋙ e.inverse :=
  let a := rationalCuspidalAubertIso.{u,v} hG i ν hi hν t ht
  a ≪≫ e.unitIso ≪≫ Functor.isoWhiskerLeft e.functor
    (Functor.isoWhiskerRight (NatIso.op a) e.inverse)

end Langlands.Aubert.General.RationalPointFamily
