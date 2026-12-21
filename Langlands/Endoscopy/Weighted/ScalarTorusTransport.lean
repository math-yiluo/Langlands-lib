import Langlands.Endoscopy.Weighted.ScalarTorusCup
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.GroupScheme.CocharacterTransportNaturality
import Langlands.GroupScheme.Reductive.StarActionFiniteStageTowerProjection

/-! # Transport of geometric points and finite cocharacters under scalar extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open LocalDuality ClassFieldTheory.Local StarActionFiniteStage
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory TensorProduct

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

variable {F E P K L : Type u} [Field F] [Field E] [Field P] [Field K] [Field L]
    [Algebra F E] [Algebra F P] [Algebra E P] [IsScalarTower F E P]
    [Algebra F K] [Algebra P K] [IsScalarTower F P K]
    [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    [Algebra P L] [IsScalarTower E P L]
    {M : GroupScheme (Spec (CommRingCat.of F))}
    {N : GroupScheme (Spec (CommRingCat.of E))}

namespace ScalarPoints
local notation "ME" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F E)) M

variable (j : K ≃ₐ[F] L) (i : (GroupScheme.baseChange (algebraBaseMap F E)).obj M ⟶ N)

/-- Restrict the Galois action along the base extension in compatible coordinates. -/
def restrict : Gal(L/E) →* Gal(K/F) :=
  j.autCongr.symm.toMonoidHom.comp (AlgEquiv.restrictScalarsHom F)

theorem restrict_apply (σ : Gal(L/E)) (x : K) : j (restrict j σ x) = σ (j x) :=
  j.apply_symm_apply _

theorem finite [IsGalois F P] [IsGalois E P]
    (hj : ∀ x : P, j (algebraMap P K x) = algebraMap P L x) (σ : Gal(L/E)) :
    (restrict j σ).restrictNormal P = (σ.restrictNormal P).restrictScalars F := by
  ext x
  apply (algebraMap P K).injective
  apply j.injective
  rw [AlgEquiv.restrictNormal_commutes, restrict_apply, hj, hj]
  exact (σ.restrictNormal_commutes P x).symm

/-- Change the base field on points and apply the given group homomorphism. -/
def change (P : Type u) [Field P] [Algebra F P] [Algebra E P] [IsScalarTower F E P] :
    affinePoints M (CommAlgCat.of F P) →* affinePoints N (CommAlgCat.of E P) :=
  (affinePointsTarget ME i (CommAlgCat.of E P)).comp
    (Lie.affineBaseChangeEquiv F E M P).symm.toMonoidHom

/-- Apply a coefficient isomorphism before changing the ground field. -/
def transport : affinePoints M (CommAlgCat.of F K) →* affinePoints N (CommAlgCat.of E L) :=
  (change i L).comp (Lie.affineMap M j.toAlgHom)

omit [Algebra P L] [IsScalarTower E P L] in
theorem natural (f : P →ₐ[E] L) (x : affinePoints M (CommAlgCat.of F P)) :
    change i L (Lie.affineMap M (f.restrictScalars F) x) =
      Lie.affineMap N f (change i P x) := by
  let a := Lie.affineBaseChangeEquiv F E M P
  have h : (Lie.affineBaseChangeEquiv F E M L).symm
      (Lie.affineMap M (f.restrictScalars F) x) = Lie.affineMap ME f (a.symm x) := by
    apply (Lie.affineBaseChangeEquiv F E M L).injective
    rw [MulEquiv.apply_symm_apply, Lie.affineBaseChangeEquiv_naturality,
      show Lie.affineBaseChangeEquiv F E M P (a.symm x) = x from a.apply_symm_apply x]
  change (Lie.affineBaseChangeEquiv F E M L).symm (Lie.affineMap M (f.restrictScalars F) x) ≫
    i.hom.hom = Lie.affineMap N f (a.symm x ≫ i.hom.hom)
  rw [h, Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]

theorem action (σ : Gal(L/E)) (x : affinePoints M (CommAlgCat.of F K)) :
    transport j i (restrict j σ • x) = σ • transport j i x := by
  have h : j.toAlgHom.comp (restrict j σ).toAlgHom =
      (σ.toAlgHom.restrictScalars F).comp j.toAlgHom := AlgHom.ext (restrict_apply j σ)
  change change i L (Lie.affineMap M j.toAlgHom (Lie.affineMap M (restrict j σ).toAlgHom x)) =
    Lie.affineMap N σ.toAlgHom (change i L (Lie.affineMap M j.toAlgHom x))
  rw [← Lie.affineMap_comp, h, Lie.affineMap_comp, natural]

theorem extend (hj : ∀ x : P, j (algebraMap P K x) = algebraMap P L x)
    (x : affinePoints M (CommAlgCat.of F P)) :
    transport j i (GaloisPoint.relativeExtend F P K M x) =
      GaloisPoint.relativeExtend E P L N (change i P x) := by
  have h : j.toAlgHom.comp (IsScalarTower.toAlgHom F P K) =
      (IsScalarTower.toAlgHom E P L).restrictScalars F := AlgHom.ext hj
  change change i L (Lie.affineMap M j.toAlgHom (Lie.affineMap M (IsScalarTower.toAlgHom F P K) x)) =
    Lie.affineMap N (IsScalarTower.toAlgHom E P L) (change i P x)
  rw [← Lie.affineMap_comp, h, natural]

end ScalarPoints

namespace ScalarTorusCup
variable {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {U : CommGroupScheme (Spec (CommRingCat.of E))} (i : baseChanged F E T ≅ U)

local notation "b" => algebraBaseMap F E
local notation "c" => algebraBaseMap F P
local notation "a" => algebraBaseMap E P
local notation "hc" => Lie.algebraBaseMap_tower (k := F) (K := E) (L := P)
local notation "e" => towerIsoOf b a T c hc
local notation "d" => Functor.mapIso (CommGroupScheme.baseChange a) i

/-- Direct and iterated base change followed by the given isomorphism. -/
def factor (P : Type u) [Field P] [Algebra F P] [Algebra E P] [IsScalarTower F E P] :
    baseChanged F P T ≅ baseChanged E P U :=
  towerIsoOf (algebraBaseMap F E) (algebraBaseMap E P) T (algebraBaseMap F P)
    (Lie.algebraBaseMap_tower (k := F) (K := E) (L := P)) ≪≫
      (CommGroupScheme.baseChange (algebraBaseMap E P)).mapIso i

theorem factor_action (h : IsSplitTorus (baseChanged F P T).toGrp) (σ : Gal(P/E))
    (ν : cocharacterLattice (baseChanged F P T)) :
    cocharacterLattice.congr (factor i P)
        (cocharacterLattice.galoisRepresentation F P T (σ.restrictScalars F) ν) =
      cocharacterLattice.galoisRepresentation E P U σ (cocharacterLattice.congr (factor i P) ν) := by
  have hcomp (v : cocharacterLattice (baseChanged F P T)) :
      cocharacterLattice.congr (factor i P) v = cocharacterLattice.congr d
        (cocharacterLattice.congr e v) := (Category.assoc v (e).hom (d).hom).symm
  rw [hcomp, hcomp, cocharacterLattice.galoisRepresentation_scalarExtension F E P T h]
  exact congrArg Additive.ofMul (transportCocharacter_naturality a (galoisBaseMap E P σ)
    (galoisBaseMap_over E P σ) (CommGroupScheme.groupHom i.hom)
    (CommGroupScheme.groupHom (cocharacterLattice.congr e ν))).symm

/-- The lattice identification on the two finite representations. -/
def comparison (h : IsSplitTorus (baseChanged F P T).toGrp) :
    ScalarCup (latticeRepresentation F P T) (latticeRepresentation E P U) where
  lattice := (cocharacterLattice.congr (factor i P)).toIntLinearEquiv.restrictScalars (ULift.{u} ℤ)
  action := factor_action i h

open GaloisPointComparison (baseChangeCoeffEquiv)

private def tower (F E P : Type u) [Field F] [Field E] [Field P]
    [Algebra F E] [Algebra F P] [Algebra E P] [IsScalarTower F E P]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    baseChanged F P T ≅ baseChanged E P (baseChanged F E T) :=
  towerIsoOf (algebraBaseMap F E) (algebraBaseMap E P) T (algebraBaseMap F P)
    (Lie.algebraBaseMap_tower (k := F) (K := E) (L := P))

private theorem tower_points (x : rationalPoints (baseChanged E P (baseChanged F E T)).toGrp) :
    Lie.affineBaseChangeEquiv F E T.toGrp P
      (baseChangeCoeffEquiv E P (baseChanged F E T).toGrp x) =
    baseChangeCoeffEquiv F P T.toGrp
      (rationalPoints.map (CommGroupScheme.groupHom (tower F E P T).inv) x) := by
  rw [show CommGroupScheme.groupHom (tower F E P T).inv =
    (groupTowerIsoOf b a c hc T.toGrp).inv from
      cocharacterLattice.groupHom_towerIsoOf_inv b a T c hc]
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, GaloisPointComparison.baseChangeCoeffEquiv_left,
    GaloisPointComparison.baseChangeCoeffEquiv_left, rationalPoints.map_apply,
    Over.comp_left, Category.assoc, Category.assoc]
  exact congrArg (x.left ≫ ·) (groupTowerIsoOf_inv_projection b a c hc T.toGrp).symm

private theorem map_cancel {V W : CommGroupScheme (Spec (CommRingCat.of P))} (f : V ≅ W)
    (x : rationalPoints V.toGrp) :
    rationalPoints.map (CommGroupScheme.groupHom f.inv)
      (rationalPoints.map (CommGroupScheme.groupHom f.hom) x) = x := by
  rw [rationalPoints.map_apply, rationalPoints.map_apply, ← comp_groupHom_comp, Iso.hom_inv_id]
  exact Category.comp_id _

private theorem direct_points (x : rationalPoints (baseChanged F P T).toGrp) :
    (Lie.affineBaseChangeEquiv F E T.toGrp P).symm (baseChangeCoeffEquiv F P T.toGrp x) =
      baseChangeCoeffEquiv E P (baseChanged F E T).toGrp
        (rationalPoints.map (CommGroupScheme.groupHom (tower F E P T).hom) x) :=
  (Lie.affineBaseChangeEquiv F E T.toGrp P).symm_apply_eq.mpr
    ((tower_points (E := E) (T := T)
      (rationalPoints.map (CommGroupScheme.groupHom (tower F E P T).hom) x)).trans
        (congrArg (baseChangeCoeffEquiv F P T.toGrp) (map_cancel (tower F E P T) x))).symm

/-- The underlying homomorphism of the base-changed group. -/
def groupMap : (GroupScheme.baseChange (algebraBaseMap F E)).obj T.toGrp ⟶ U.toGrp :=
  CommGroupScheme.groupHom i.hom

private theorem map_trans {V W Z : CommGroupScheme (Spec (CommRingCat.of P))}
    (f : V ≅ W) (g : W ≅ Z) (x : rationalPoints V.toGrp) :
    rationalPoints.map (CommGroupScheme.groupHom g.hom)
      (rationalPoints.map (CommGroupScheme.groupHom f.hom) x) =
    rationalPoints.map (CommGroupScheme.groupHom (f ≪≫ g).hom) x :=
  (comp_groupHom_comp x f.hom g.hom).symm

omit [Algebra F P] [IsScalarTower F E P] in
private theorem target_factor {V : CommGroupScheme (Spec (CommRingCat.of P))}
    {W : CommGroupScheme (Spec (CommRingCat.of E))}
    (f : V ≅ baseChanged E P W) (g : W ≅ U) (x : rationalPoints V.toGrp) :
    affinePointsTarget W.toGrp (CommGroupScheme.groupHom g.hom) (CommAlgCat.of E P)
      (baseChangeCoeffEquiv E P W.toGrp (rationalPoints.map (CommGroupScheme.groupHom f.hom) x)) =
    baseChangeCoeffEquiv E P U.toGrp (rationalPoints.map (CommGroupScheme.groupHom
      (f ≪≫ (CommGroupScheme.baseChange (algebraBaseMap E P)).mapIso g).hom) x) :=
  (GaloisPointComparison.baseChangeCoeffEquiv_map E P (CommGroupScheme.groupHom g.hom)
    (rationalPoints.map (CommGroupScheme.groupHom f.hom) x)).symm.trans
    (congrArg (baseChangeCoeffEquiv E P U.toGrp) (map_trans f
      ((CommGroupScheme.baseChange (algebraBaseMap E P)).mapIso g) x))

private theorem change_points (x : rationalPoints (baseChanged F P T).toGrp) :
    ScalarPoints.change (M := T.toGrp) (groupMap i) P (baseChangeCoeffEquiv F P T.toGrp x) =
    affinePointsTarget (baseChanged F E T).toGrp (CommGroupScheme.groupHom i.hom) (CommAlgCat.of E P)
      (baseChangeCoeffEquiv E P (baseChanged F E T).toGrp
        (rationalPoints.map (CommGroupScheme.groupHom (tower F E P T).hom) x)) :=
  congrArg (affinePointsTarget (baseChanged F E T).toGrp (CommGroupScheme.groupHom i.hom)
    (CommAlgCat.of E P)) (direct_points (E := E) x)

private theorem factor_points_aux
    (f : baseChanged F P T ≅ baseChanged E P (baseChanged F E T))
    (x : rationalPoints (baseChanged F P T).toGrp)
    (hx : ScalarPoints.change (M := T.toGrp) (groupMap i) P (baseChangeCoeffEquiv F P T.toGrp x) =
      affinePointsTarget (baseChanged F E T).toGrp (CommGroupScheme.groupHom i.hom) (CommAlgCat.of E P)
        (baseChangeCoeffEquiv E P (baseChanged F E T).toGrp
          (rationalPoints.map (CommGroupScheme.groupHom f.hom) x))) :
    ScalarPoints.change (M := T.toGrp) (groupMap i) P (baseChangeCoeffEquiv F P T.toGrp x) =
    baseChangeCoeffEquiv E P U.toGrp
      (rationalPoints.map (CommGroupScheme.groupHom (f ≪≫ d).hom) x) :=
  hx.trans (target_factor (P := P) (E := E) (V := baseChanged F P T)
    (W := baseChanged F E T) (U := U) f i x)

omit [Algebra F E] [IsScalarTower F E P] in
private theorem map_evaluate (f : baseChanged F P T ≅ baseChanged E P U)
    (x : Additive Pˣ) (ν : cocharacterLattice (baseChanged F P T)) :
    baseChangeCoeffEquiv E P U.toGrp (rationalPoints.map (CommGroupScheme.groupHom f.hom)
      ((unitsPointEquiv P x).toMul ≫ (CommGroupScheme.groupHom ν).hom.hom)) =
    (coefficientEvaluation E P U (x ⊗ₜ[ULift.{u} ℤ] cocharacterLattice.congr f ν)).toMul :=
  congrArg (baseChangeCoeffEquiv E P U.toGrp)
    (comp_groupHom_comp (unitsPointEquiv P x).toMul ν f.hom).symm

private theorem eval_aux
    (f : baseChanged F P T ≅ baseChanged E P (baseChanged F E T))
    (hx : ∀ x : rationalPoints (baseChanged F P T).toGrp,
      ScalarPoints.change (M := T.toGrp) (groupMap i) P (baseChangeCoeffEquiv F P T.toGrp x) =
      affinePointsTarget (baseChanged F E T).toGrp (CommGroupScheme.groupHom i.hom) (CommAlgCat.of E P)
        (baseChangeCoeffEquiv E P (baseChanged F E T).toGrp
          (rationalPoints.map (CommGroupScheme.groupHom f.hom) x)))
    (q : baseChanged F P T ≅ baseChanged E P U) (hq : f ≪≫ d = q)
    (x : Additive Pˣ) (ν : cocharacterLattice (baseChanged F P T)) :
    ScalarPoints.change (M := T.toGrp) (groupMap i) P
      (coefficientEvaluation F P T (x ⊗ₜ[ULift.{u} ℤ] ν)).toMul =
    (coefficientEvaluation E P U
      (x ⊗ₜ[ULift.{u} ℤ] cocharacterLattice.congr q ν)).toMul := by
  subst q
  exact (factor_points_aux i f _ (hx ((unitsPointEquiv P x).toMul ≫ (CommGroupScheme.groupHom ν).hom.hom))).trans
    (map_evaluate (f ≪≫ d) x ν)

theorem factor_evaluation (x : Additive Pˣ) (ν : cocharacterLattice (baseChanged F P T)) :
    ScalarPoints.change (groupMap i) P
      (coefficientEvaluation F P T (x ⊗ₜ[ULift.{u} ℤ] ν)).toMul =
    (coefficientEvaluation E P U
      (x ⊗ₜ[ULift.{u} ℤ] cocharacterLattice.congr (factor i P) ν)).toMul :=
  eval_aux i (tower F E P T) (change_points (P := P) i) (factor i P) rfl x ν

private theorem compare_evaluation (h : IsSplitTorus (baseChanged F P T).toGrp)
    (x : Additive Pˣ) (ν : cocharacterLattice (baseChanged F P T)) :
    ScalarPoints.change (groupMap i) P
      (coefficientEvaluation F P T (x ⊗ₜ[ULift.{u} ℤ] ν)).toMul =
    (coefficientEvaluation E P U (x ⊗ₜ[ULift.{u} ℤ] (comparison i h).lattice ν)).toMul :=
  factor_evaluation i x ν

private theorem extend_eval (j : K ≃ₐ[F] L)
    (hj : ∀ x : P, j (algebraMap P K x) = algebraMap P L x)
    (f : (GroupScheme.baseChange (algebraBaseMap F E)).obj T.toGrp ⟶ U.toGrp)
    (v : affinePoints T.toGrp (CommAlgCat.of F P)) (w : affinePoints U.toGrp (CommAlgCat.of E P))
    (hw : ScalarPoints.change (M := T.toGrp) f P v = w) :
    ScalarPoints.transport (M := T.toGrp) j f (GaloisPoint.relativeExtend F P K T.toGrp v) =
      GaloisPoint.relativeExtend E P L U.toGrp w :=
  (ScalarPoints.extend j f hj v).trans (congrArg (GaloisPoint.relativeExtend E P L U.toGrp) hw)

private def assemble [IsGalois F P] [IsGalois E P] (j : K ≃ₐ[F] L)
    (hj : ∀ x : P, j (algebraMap P K x) = algebraMap P L x)
    (f : (GroupScheme.baseChange (algebraBaseMap F E)).obj T.toGrp ⟶ U.toGrp)
    (C : ScalarCup (latticeRepresentation F P T) (latticeRepresentation E P U))
    (heval : ∀ (x : Additive Pˣ) (ν : cocharacterLattice (baseChanged F P T)),
      ScalarPoints.change (M := T.toGrp) f P
        (coefficientEvaluation F P T (x ⊗ₜ[ULift.{u} ℤ] ν)).toMul =
      (coefficientEvaluation E P U (x ⊗ₜ[ULift.{u} ℤ] C.lattice ν)).toMul) :
    ScalarTorusCup P K L T U where
  cup := C
  restrict := ScalarPoints.restrict j
  finite := ScalarPoints.finite j hj
  points := ScalarPoints.transport (M := T.toGrp) j f
  action := ScalarPoints.action (M := T.toGrp) j f
  pure x ν := extend_eval (T := T) (U := U) j hj f _ _ (heval x ν)

/-- An isomorphism of the extended torus and compatible embeddings of the
common splitting field give the data for restriction of the torus pairing. -/
def ofIso [IsGalois F P] [IsGalois E P] (j : K ≃ₐ[F] L)
    (hj : ∀ x : P, j (algebraMap P K x) = algebraMap P L x)
    (h : IsSplitTorus (baseChanged F P T).toGrp) : ScalarTorusCup P K L T U :=
  assemble j hj (groupMap i) (comparison i h) (compare_evaluation i h)

end ScalarTorusCup
end Langlands.Endoscopy.Weighted
