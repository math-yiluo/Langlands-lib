import Langlands.Endoscopy.Weighted.LatticeExponential
import Langlands.Endoscopy.LocalDuality.TorusCupDescent

/-! # Integral forms as characters on geometric torus points -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricIntegralForms
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open LocalDuality ClassFieldTheory.Local GaloisCohomology Tate LatticeExponential Multiplicative
open scoped _root_.CategoryTheory.MonObj TensorProduct

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable (F K : Type) [Field F] [Field K] [Algebra F K]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

abbrev Lattice := cocharacterLattice (baseChanged F K T)
abbrev Points := affinePoints T.toGrp (CommAlgCat.of F K)

def point (v : Kˣ) (x : Lattice F K T) : Points F K T :=
  (coefficientEvaluation F K T (Additive.ofMul v ⊗ₜ[IntegralScalar.{0}] x)).toMul

theorem point_induction (hT : IsSplitTorus (baseChanged F K T).toGrp)
    {P : Points F K T → Prop} (a : Points F K T)
    (hp : ∀ v x, P (point F K T v x)) (hm : ∀ a b, P a → P b → P (a * b)) : P a := by
  obtain ⟨t, ht⟩ := (coefficientPointEquiv F K T hT).surjective (Additive.ofMul a)
  rw [show a = (coefficientPointEquiv F K T hT t).toMul from congrArg Additive.toMul ht.symm]
  clear ht
  induction t using TensorProduct.inductionOn with
  | tmul v x => exact hp v.toMul x
  | add s t hs ht => rw [map_add]; exact hm _ _ hs ht

theorem act_point (σ : K ≃ₐ[F] K) (v : Kˣ) (x : Lattice F K T) :
    GaloisPoint.conjugate F K T.toGrp σ (point F K T v x) =
      point F K T (Units.map σ.toMonoidHom v) (torusAction F K T σ x) :=
  congrArg Additive.toMul (coefficientEvaluation_galois_tmul F K T σ (Additive.ofMul v) x).symm

open StarActionFiniteStage in
private theorem tower (E : Type) [Field E] [Algebra F E] [Algebra E K] [IsScalarTower F E K]
    (x : Lattice F E T) : Geometry.Building.Kottwitz.extendGeometricCocharacters F E K T x =
      cocharacterLattice.towerExtension F E K T x := by
  let b := algebraBaseMap F E
  let j := algebraBaseMap E K
  let c := algebraBaseMap F K
  let i := towerIsoOf b j T c Lie.algebraBaseMap_tower
  apply Additive.toMul.injective
  change _ = CommGroupScheme.groupHom (cocharacterLattice.baseChange j (baseChanged F E T) x) ≫
    CommGroupScheme.groupHom i.inv
  unfold i
  rw [cocharacterLattice.groupHom_towerIsoOf_inv]
  rfl

theorem extend_point (E : Type) [Field E] [Algebra F E] [Algebra E K] [IsScalarTower F E K]
    (v : Eˣ) (x : Lattice F E T) :
    GaloisPoint.relativeExtend F E K T.toGrp (point F E T v x) =
      point F K T (Units.map (algebraMap E K).toMonoidHom v)
        (cocharacterLattice.towerExtension F E K T x) := by
  rw [← tower]
  exact Geometry.Building.Kottwitz.relativeExtend_coefficientEvaluation_tmul F E K T
    (Additive.ofMul v) x

variable (hT : IsSplitTorus (baseChanged F K T).toGrp)

private def contract (l : Lattice F K T →+ ℤ) : Additive (Points F K T) →+ Additive Kˣ :=
  let b := ((ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).symm.toLinearMap.comp
    l.toIntLinearMap).restrictScalars (ULift.{0} ℤ)
  (Tate.contractRight (unitsRepresentation F K) (latticeRepresentation F K T) b).toAddMonoidHom.comp
    (coefficientPointEquiv F K T hT).symm.toAddMonoidHom

private theorem contract_point (l : Lattice F K T →+ ℤ) (v : Kˣ) (x : Lattice F K T) :
    (contract F K T hT l (Additive.ofMul (point F K T v x))).toMul = v ^ l x := by
  let b := ((ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).symm.toLinearMap.comp
    l.toIntLinearMap).restrictScalars (ULift.{0} ℤ)
  change (Tate.contractRight (unitsRepresentation F K) (latticeRepresentation F K T) b
    ((coefficientPointEquiv F K T hT).symm (coefficientPointEquiv F K T hT
      (Additive.ofMul v ⊗ₜ[ULift.{0} ℤ] x)))).toMul = _
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg Additive.toMul (Int.cast_smul_eq_zsmul (ULift.{0} ℤ) (l x) (Additive.ofMul v))

include hT in
theorem point_ext {N : Type} [Monoid N] {f g : Points F K T →* N}
    (h : ∀ v x, f (point F K T v x) = g (point F K T v x)) : f = g := by
  ext p
  induction p using point_induction F K T hT with
  | hp v x => exact h v x
  | hm p q hp hq => rw [_root_.map_mul, _root_.map_mul, hp, hq]

/-- Evaluation is the contraction against the inverse tensor coordinate. -/
def evaluate : Forms (Lattice F K T) ℤ →* Points F K T →* Kˣ :=
  MonoidHom.mk' (fun l => (contract F K T hT l.toAdd).toMultiplicative) (by
    intro a b
    apply point_ext F K T hT
    intro v x
    change (contract F K T hT (a * b).toAdd (Additive.ofMul (point F K T v x))).toMul =
      (contract F K T hT a.toAdd (Additive.ofMul (point F K T v x))).toMul *
      (contract F K T hT b.toAdd (Additive.ofMul (point F K T v x))).toMul
    rw [contract_point, contract_point, contract_point]
    exact zpow_add _ _ _)

theorem evaluate_point (l : Forms (Lattice F K T) ℤ) (v : Kˣ) (x : Lattice F K T) :
    evaluate F K T hT l (point F K T v x) = v ^ l.toAdd x :=
  contract_point F K T hT l.toAdd v x

theorem evaluate_action (σ : K ≃ₐ[F] K) (l : Forms (Lattice F K T) ℤ) (p : Points F K T) :
    evaluate F K T hT (formMap (torusAction F K T σ⁻¹).toAddMonoidHom l)
        (GaloisPoint.conjugate F K T.toGrp σ p) =
      Units.map σ.toMonoidHom (evaluate F K T hT l p) := by
  induction p using point_induction F K T hT with
  | hp v x =>
    rw [act_point, evaluate_point, evaluate_point, formMap_apply, LinearMap.toAddMonoidHom_coe,
      Representation.inv_self_apply, map_zpow]
  | hm p q hp hq => rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_mul, hp, hq]

variable {T} {U : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ U)

def post : Lattice F K T →+ Lattice F K U :=
  CommGroupScheme.postcompose ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f) _

abbrev push : Points F K T →* Points F K U :=
  affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)

theorem push_point (v : Kˣ) (x : Lattice F K T) :
    push F K f (point F K T v x) = point F K U v (post F K f x) := by
  unfold point
  rw [coefficientEvaluation_tmul, coefficientEvaluation_tmul]
  change affinePointsTarget _ _ _ (GaloisPointComparison.baseChangeCoeffEquiv F K T.toGrp _) =
    GaloisPointComparison.baseChangeCoeffEquiv F K U.toGrp _
  rw [← GaloisPointComparison.baseChangeCoeffEquiv_map]
  congr 1

theorem evaluate_post (hU : IsSplitTorus (baseChanged F K U).toGrp)
    (l : Forms (Lattice F K U) ℤ) (p : Points F K T) :
    evaluate F K T hT (formMap (post F K f) l) p = evaluate F K U hU l (push F K f p) := by
  induction p using point_induction F K T hT with
  | hp v x => rw [push_point, evaluate_point, evaluate_point, formMap_apply]
  | hm p q hp hq => rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, hp, hq]

end Langlands.Endoscopy.Weighted.GeometricIntegralForms
