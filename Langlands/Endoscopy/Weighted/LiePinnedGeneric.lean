import Langlands.Endoscopy.Weighted.LiePinnedIntegral
import Langlands.GroupScheme.GaloisPointTowerBaseChange
import Langlands.GroupScheme.Torus.SignedWeightTransport
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # Pinned integral coordinates from a generic torus isomorphism -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LiePinnedIntegral

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Ramification.Local Langlands.AlgebraicGeometry.PointTopology LieIntegralChart
open scoped _root_.CategoryTheory.MonObj ValuativeRel

variable {F L K : Type} [Field F] [Field L] [Algebra F L]
  [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K]
  {I : Type} [Fintype I]

private theorem value_coordinate (L K : Type) [Field L] [Field K] [Algebra L K]
    (v : I → Kˣ) (j : I) :
    Lie.characterValue ((splitTorus.characterLatticeEquiv L I).symm (Pi.basisFun ℤ I j))
      (sectionOfUnits L K I v) = v j := by
  classical
  rw [Pi.basisFun_apply, splitTorus.characterValue_characterLatticeEquiv_symm,
    splitTorus.exponentValue_single]
  let q := Units.mapEquiv
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv
  change q (splitTorus.pointsEquiv I (ringTest L K) (sectionOfUnits L K I v) j) = _
  erw [sectionOfUnits, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact q.apply_symm_apply (v j)

private theorem value_iso {k : Type} [Field k] {A : Type} [Field A] [Algebra k A]
    {T T' : CommGroupScheme (Spec (CommRingCat.of k))} (e : T.toGrp ≅ T'.toGrp)
    (χ : characterLattice T') (x : Lie.AffinePoints T'.toGrp A) :
    Lie.characterValue (characterLattice.comapIso e χ) (x ≫ e.inv.hom.hom) =
      Lie.characterValue χ x := by
  refine (Lie.characterValue_comp (Additive.ofMul e.hom : T ⟶ T') χ _).trans ?_
  have h : (x ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = x := by
    rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id]
    exact Category.comp_id _
  exact congrArg (Lie.characterValue χ) h

variable (F L K) (T : CommGroupScheme (Spec (CommRingCat.of F)))

set_option maxHeartbeats 600000

private def torusTower :
    ((CommGroupScheme.baseChange (algebraBaseMap L K)).obj
      ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)).toGrp ≅
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp :=
  towerBaseChangeIso F L K T.toGrp

private def transport (S : CommGroupScheme (Spec (CommRingCat.of L)))
    (R : CommGroupScheme (Spec (CommRingCat.of K)))
    (e : ((CommGroupScheme.baseChange (algebraBaseMap L K)).obj S).toGrp ≅ R.toGrp)
    (h : IsSplitTorus S.toGrp) : characterLattice S ≃ₗ[ℤ] characterLattice R :=
  ((characterLattice.baseChangeEquiv (algebraBaseMap L K) S h).trans
    (characterLattice.comapIso e.symm)).toIntLinearEquiv

private def pushPoint (S : CommGroupScheme (Spec (CommRingCat.of L)))
    (R : CommGroupScheme (Spec (CommRingCat.of K)))
    (e : ((CommGroupScheme.baseChange (algebraBaseMap L K)).obj S).toGrp ≅ R.toGrp)
    (x : Lie.AffinePoints S.toGrp K) : Lie.AffinePoints R.toGrp K :=
  (Lie.affineBaseChangeEquiv L K S.toGrp K).symm x ≫ e.hom.hom.hom

private theorem value_extended (S : CommGroupScheme (Spec (CommRingCat.of L)))
    (R : CommGroupScheme (Spec (CommRingCat.of K)))
    (e : ((CommGroupScheme.baseChange (algebraBaseMap L K)).obj S).toGrp ≅ R.toGrp)
    (h : IsSplitTorus S.toGrp) (χ : characterLattice S)
    (x : Lie.AffinePoints S.toGrp K) :
    Lie.characterValue (transport L K S R e h χ) (pushPoint L K S R e x) =
      Lie.characterValue χ x := by
  let t := (Lie.affineBaseChangeEquiv L K S.toGrp K).symm x
  refine (value_iso (T := R)
    (T' := (CommGroupScheme.baseChange (algebraBaseMap L K)).obj S)
    e.symm (characterLattice.baseChange (algebraBaseMap L K) S χ) t).trans ?_
  refine (Lie.characterValue_baseChange L K (T := S) χ t).trans ?_
  exact congrArg (Lie.characterValue χ)
    ((Lie.affineBaseChangeEquiv L K S.toGrp K).apply_symm_apply x)

/-- Comparison of characters by extension to the geometric field, followed by
    the canonical identification with the one-step base change. -/
def extendCharacters
    (h : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp) :
    characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T) ≃ₗ[ℤ]
      characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) :=
  transport L K _ _ (torusTower F L K T) h

def extendPoint (x : Lie.AffinePoints
    ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp K) :
    Lie.AffinePoints ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp K :=
  pushPoint L K _ _ (torusTower F L K T) x

theorem extendCharacters_value
    (h : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp)
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T))
    (x : Lie.AffinePoints ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp K) :
    Lie.characterValue (extendCharacters F L K T h χ) (extendPoint F L K T x) =
      Lie.characterValue χ x :=
  value_extended L K ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (torusTower F L K T) h χ x

private theorem project {A B C D E : Scheme} (x : A ⟶ B) (y : A ⟶ D)
    (f : B ⟶ C) (g : C ⟶ E) (p : B ⟶ D) (q : D ⟶ E)
    (hf : f ≫ g = p ≫ q) (hp : x ≫ p = y) :
    (x ≫ f) ≫ g = y ≫ q := by
  rw [Category.assoc, hf, ← Category.assoc, hp]

theorem extendPoint_apply (x : Lie.AffinePoints
    ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp K) :
    Lie.affineBaseChangeEquiv F K T.toGrp K (extendPoint F L K T x) =
      Lie.affineBaseChangeEquiv F L T.toGrp K x := by
  let S := (CommGroupScheme.baseChange (algebraBaseMap F L)).obj T
  let t := (Lie.affineBaseChangeEquiv L K S.toGrp K).symm x
  have e : t.left ≫ Limits.pullback.fst S.toGrp.X.hom (algebraBaseMap L K) = x.left :=
    (Lie.affineBaseChangeEquiv_left L K S.toGrp K t).symm.trans
      (congrArg (fun p => p.left) ((Lie.affineBaseChangeEquiv L K S.toGrp K).apply_symm_apply x))
  apply Over.OverMorphism.ext
  refine (Lie.affineBaseChangeEquiv_left F K T.toGrp K _).trans
    (Eq.trans ?_ (Lie.affineBaseChangeEquiv_left F L T.toGrp K x).symm)
  exact project t.left x.left (torusTower F L K T).hom.hom.hom.left
    (Limits.pullback.fst T.toGrp.X.hom (algebraBaseMap F K))
    (Limits.pullback.fst S.toGrp.X.hom (algebraBaseMap L K))
    (Limits.pullback.fst T.toGrp.X.hom (algebraBaseMap F L))
    (towerBaseChangeIso_hom_fst F L K T.toGrp) e

private theorem forget_point (G : GroupScheme (Spec (CommRingCat.of F)))
    (t : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap F L)).obj G) K) :
    (affinePointsBaseChangeMulEquiv F L K G).symm t =
      Lie.affineBaseChangeEquiv F L G K t := by
  apply Over.OverMorphism.ext
  exact (affinePointsBaseChangeMulEquiv_symm_left F L K G t).trans
    (Lie.affineBaseChangeEquiv_left F L G K t).symm

variable {F L K} [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (O : LocalField.TopologicalData F L) (N : DiagramPinned F K)
  (H : LocalFieldIntegralModel F N.group)

/-- A generic splitting compatible with the integral model supplies the basis
    and point comparison used for integral descent. -/
def ofGeneric (hs : IsSplitTorus ((CommGroupScheme.baseChange
      (algebraBaseMap F (IntermediateField.fixedField (inertia O F)))).obj N.pin.torus).toGrp)
    (i : splitTorus (Spec (CommRingCat.of ↥O.Integers)) I ⟶ (lieModelExtension O H).group)
    (hi : IsClosedSubgroup i)
    (e : ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj N.pin.torus).toGrp ≅
      splitTorus (Spec (CommRingCat.of L)) I)
    (he : (lieModelExtension O H).genericSplitTorusHom i =
      e.inv ≫ (GroupScheme.baseChange (algebraBaseMap F L)).map N.pin.inclusion) :
    LiePinnedIntegral O N H where
  split := hs
  index := I
  torus := i
  closed := hi
  basis := (SignedWeightTransport.characterBasis e (Pi.basisFun ℤ I)).map
    (extendCharacters F L K N.pin.torus ⟨I, inferInstance, ⟨e⟩⟩)
  compare := by
    intro v
    let x := sectionOfUnits L K I v ≫ e.inv.hom.hom
    refine ⟨extendPoint F L K N.pin.torus x, ?_, fun j => ?_⟩
    · refine Eq.trans ?_ (Lie.affineBaseChangeEquiv_target F K N.pin.inclusion
        (extendPoint F L K N.pin.torus x)).symm
      refine Eq.trans ?_ (congrArg (fun p => p ≫ N.pin.inclusion.hom.hom)
        (extendPoint_apply F L K N.pin.torus x)).symm
      refine Eq.trans ?_ (Lie.affineBaseChangeEquiv_target F L N.pin.inclusion x)
      rw [generic, MonoidHom.comp_apply, MonoidHom.comp_apply, he]
      refine Eq.trans (forget_point F L K N.group _) ?_
      exact congrArg (Lie.affineBaseChangeEquiv F L N.group K)
        (Category.assoc (sectionOfUnits L K I v) e.inv.hom.hom
          ((GroupScheme.baseChange (algebraBaseMap F L)).map N.pin.inclusion).hom.hom).symm
    · refine (extendCharacters_value F L K N.pin.torus ⟨I, inferInstance, ⟨e⟩⟩
        (SignedWeightTransport.characterBasis e (Pi.basisFun ℤ I) j) x).trans ?_
      exact (value_iso (T := (CommGroupScheme.baseChange (algebraBaseMap F L)).obj N.pin.torus)
        (T' := splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I) e
        ((splitTorus.characterLatticeEquiv L I).symm (Pi.basisFun ℤ I j))
        (sectionOfUnits L K I v)).trans (value_coordinate L K v j)

end Langlands.Endoscopy.Weighted.LiePinnedIntegral
