import Langlands.Endoscopy.Weighted.ScalarTorusTransport
import Langlands.GroupScheme.AffineTestComparison
import Langlands.GroupScheme.Torus.CocharacterFieldValue
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.Rational.GenericTorusCocharacter

/-! # Detecting integral cocharacter coordinates by geometric points -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ScalarPoints
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GroupScheme.StarActionFiniteStage ScalarTorusCup
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {F E P K L : Type u} [Field F] [Field E] [Field P] [Field K] [Field L]
    [Algebra F E] [Algebra F P] [Algebra E P] [IsScalarTower F E P]
    [Algebra F K] [Algebra P K] [IsScalarTower F P K]
    [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    [Algebra P L] [IsScalarTower E P L] [IsScalarTower F P L]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {U : CommGroupScheme (Spec (CommRingCat.of E))}

/-- The geometric point obtained by evaluating a cocharacter on a unit. -/
def atUnit (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (ν : cocharacterLattice (baseChanged F K T))
    (x : Kˣ) : affinePoints T.toGrp (CommAlgCat.of F K) :=
  WeilGm.cocharacterValue F K T (CommGroupScheme.groupHom ν) K x

theorem atUnit_apply (ν : cocharacterLattice (baseChanged F K T)) (x : Kˣ) :
    atUnit F K T ν x = Lie.affineBaseChangeEquiv F K T.toGrp K
      ((Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm x ≫
        (CommGroupScheme.groupHom ν).hom.hom) := rfl

theorem atUnit_congr {V : CommGroupScheme (Spec (CommRingCat.of F))}
    (a : baseChanged F K T ≅ baseChanged F K V)
    (ν : cocharacterLattice (baseChanged F K T)) (x : Kˣ) :
    atUnit F K V (cocharacterLattice.congr a ν) x = Lie.affineBaseChangeEquiv F K V.toGrp K
      ((Lie.affineBaseChangeEquiv F K T.toGrp K).symm (atUnit F K T ν x) ≫
        (CommGroupScheme.groupHom a.hom).hom.hom) := by
  rw [atUnit_apply, atUnit_apply, MulEquiv.symm_apply_apply, cocharacterLattice.congr_apply,
    ← comp_groupHom_comp]

/-- Values at the units of any infinite subfield detect all integer pairings. -/
theorem pairing_of_atUnit (R : Type u) [Field R] [Infinite R] [Algebra R K]
    {ν ν' : cocharacterLattice (baseChanged F K T)}
    (h : ∀ x : Rˣ, atUnit F K T ν (Units.map (algebraMap R K).toMonoidHom x) =
      atUnit F K T ν' (Units.map (algebraMap R K).toMonoidHom x))
    (χ : characterLattice (baseChanged F K T)) :
    latticePairing _ χ ν = latticePairing _ χ ν' := by
  apply sub_eq_zero.mp
  apply splitTorus.eq_zero_of_forall_units_zpow_eq_one (k := R)
  intro u
  apply Units.map_injective (f := (algebraMap R K).toMonoidHom) (algebraMap R K).injective
  rw [map_zpow, map_one]
  let x := Units.map (algebraMap R K).toMonoidHom u
  specialize h u
  rw [atUnit_apply, atUnit_apply] at h
  have e := congrArg (Lie.characterValue χ) ((Lie.affineBaseChangeEquiv F K T.toGrp K).injective h)
  rw [CoordinateWeights.characterValue_cocharacter, CoordinateWeights.characterValue_cocharacter] at e
  change Gm.algebraPointsEquiv K ((Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm x) ^
    latticePairing _ χ ν = Gm.algebraPointsEquiv K
      ((Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm x) ^ latticePairing _ χ ν' at e
  rw [MulEquiv.apply_symm_apply] at e
  rw [zpow_sub, e, mul_inv_cancel]

variable (a : baseChanged F E T ≅ U)
open scoped TensorProduct

/-- The two identity tests for a unit give the same coefficient point. -/
theorem atUnit_tensor (ν : cocharacterLattice (baseChanged F K T)) (x : Kˣ) :
    atUnit F K T ν x = (coefficientEvaluation F K T (Additive.ofMul x ⊗ₜ[ULift.{u} ℤ] ν)).toMul := by
  rw [atUnit_apply, coefficientEvaluation_tmul]
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, toMul_ofMul,
    GaloisPointComparison.baseChangeCoeffEquiv_left, Over.comp_left, Over.comp_left]
  exact congrArg (fun z => (z ≫ (CommGroupScheme.groupHom ν).hom.hom.left) ≫
    Limits.pullback.fst T.toGrp.X.hom (algebraBaseMap F K))
    (Gm.specIdentityTestIso_unit_left (CommRingCat.of K) x)

/-- On points over the intermediate field, the cocharacter comparison is
exactly the map from extension of scalars and the isomorphism. -/
theorem change_atUnit (ν : cocharacterLattice (baseChanged F P T)) (x : Pˣ) :
    change (M := T.toGrp) (groupMap a) P (atUnit F P T ν x) =
      atUnit E P U (cocharacterLattice.congr (factor a P) ν) x := by
  rw [atUnit_tensor, atUnit_tensor]
  exact factor_evaluation a (Additive.ofMul x) ν

private theorem atUnit_value (ν : cocharacterLattice ((CommGroupScheme.baseChange
    (algebraBaseMap F K)).obj T)) (x : Kˣ) :
    atUnit F K T ν x = WeilGm.cocharacterValue F K T (CommGroupScheme.groupHom ν) K x := rfl

private theorem extend_value (ν : cocharacterLattice ((CommGroupScheme.baseChange
    (algebraBaseMap F P)).obj T)) (x : Pˣ) :
    WeilGm.cocharacterValue F P T (CommGroupScheme.groupHom ν) K
        (Units.map (algebraMap P K).toMonoidHom x) =
      GaloisPoint.relativeExtend F P K T.toGrp (atUnit F P T ν x) :=
  WeilGm.cocharacterValue_naturality F P T (CommGroupScheme.groupHom ν) (Algebra.ofId P K) x

private theorem atUnit_tower (ν : cocharacterLattice ((CommGroupScheme.baseChange
    (algebraBaseMap F P)).obj T)) (x : Kˣ) :
    atUnit F K T (cocharacterLattice.towerExtension F P K T ν) x =
      WeilGm.cocharacterValue F P T (CommGroupScheme.groupHom ν) K x :=
  (atUnit_value (F := F) (K := K) (T := T) (cocharacterLattice.towerExtension F P K T ν) x).trans
    (cocharacterLattice.cocharacterValue_towerExtension F P K T ν x)

/-- Extending the cocharacter and its unit extends its value. -/
theorem extend_atUnit (ν : cocharacterLattice (baseChanged F P T)) (x : Pˣ) :
    atUnit F K T (cocharacterLattice.towerExtension F P K T ν)
      (Units.map (algebraMap P K).toMonoidHom x) =
    GaloisPoint.relativeExtend F P K T.toGrp (atUnit F P T ν x) := by
  exact (atUnit_tower (T := T) ν _).trans (extend_value (T := T) ν x)

omit [IsScalarTower F P L] in
/-- The geometric cocharacters over the common splitting field agree on
all units of that field after transporting geometric points. -/
theorem transport_atUnit (j : K ≃ₐ[F] L)
    (hj : ∀ z : P, j (algebraMap P K z) = algebraMap P L z)
    (ν : cocharacterLattice (baseChanged F P T)) (x : Pˣ) :
    transport (M := T.toGrp) j (groupMap a)
      (atUnit F K T (cocharacterLattice.towerExtension F P K T ν)
        (Units.map (algebraMap P K).toMonoidHom x)) =
    atUnit E L U (cocharacterLattice.towerExtension E P L U
      (cocharacterLattice.congr (factor a P) ν)) (Units.map (algebraMap P L).toMonoidHom x) := by
  rw [extend_atUnit, extend_atUnit, extend j _ hj, change_atUnit]

/-- Over a geometric coefficient field one can first extend the cocharacter
by the given coefficient map and then compare the two base changes. -/
theorem transport_geometric [Algebra K L] [IsScalarTower F K L]
    (j : K ≃ₐ[F] L) (hj : ∀ z, j z = algebraMap K L z)
    (ν : cocharacterLattice (baseChanged F K T)) (x : Kˣ) :
    transport (M := T.toGrp) j (groupMap a) (atUnit F K T ν x) =
      atUnit E L U (cocharacterLattice.congr (factor a L)
        (cocharacterLattice.towerExtension F K L T ν)) (Units.map (algebraMap K L).toMonoidHom x) := by
  rw [← change_atUnit, extend_atUnit]
  have hj' : j.toAlgHom = IsScalarTower.toAlgHom F K L := AlgHom.ext hj
  unfold transport
  rw [hj']
  rfl

end Langlands.Endoscopy.Weighted.ScalarPoints
