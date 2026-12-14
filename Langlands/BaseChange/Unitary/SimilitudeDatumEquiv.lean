import Langlands.BaseChange.Unitary.SimilitudeCoordinateEquiv
import Langlands.BaseChange.Unitary.SimilitudeDatumCopy

/-! # Naturality of cyclic similitude norms -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
open Langlands.LocalField
open scoped TensorProduct
namespace Langlands.BaseChange.Unitary
universe s r u v z w a b

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K] {n : ℕ}
    (D : UnramifiedSimilitudeDatum F n) (E : UnramifiedSimilitudeDatum K n)

/-- Isomorphisms of the two models which identify scalar extension and the generator. -/
structure SimilitudeDatumEquiv where
  base : SimilitudeCoordinateEquiv D.base E.base
  upper : SimilitudeCoordinateEquiv D.upper E.upper
  degree : D.degree = E.degree
  generator (s : D.extension.L) : upper.mult (D.generator s) = E.generator (upper.mult s)
  extend (x : D.base.M) : upper.coeff (D.coefficientExtend x) = E.coefficientExtend (base.coeff x)

namespace SimilitudeDatumEquiv
variable {D E} (e : SimilitudeDatumEquiv D E)

theorem coefficientAction (x : D.upper.M) :
    e.upper.coeff (D.coefficientAction x) = E.coefficientAction (e.upper.coeff x) := by
  let := D.base.scalar.toAlgebra
  obtain ⟨y, rfl⟩ := D.tensorCoordinates.surjective x
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul s m =>
    rw [D.tensorCoordinates_tmul]
    simp only [map_mul, D.coefficientAction_scalar, D.coefficientAction_extend, e.upper.scalar,
      e.extend, e.generator, E.coefficientAction_scalar, E.coefficientAction_extend]

theorem ambientExtend (g : D.base.H) :
    e.upper.ambient (D.ambientExtend g) = E.ambientExtend (e.base.ambient g) := by
  apply Units.ext
  funext w i j
  exact congrFun (e.extend (fun k => g.val k i j)) w

theorem ambientAction (g : D.upper.H) :
    e.upper.ambient (D.ambientAction g) = E.ambientAction (e.upper.ambient g) := by
  apply Units.ext
  funext w i j
  exact congrFun (e.coefficientAction (fun k => g.val k i j)) w

variable [NeZero n]

theorem baseChange (g : D.base.G) : e.upper.group (D.baseChange g) = E.baseChange (e.base.group g) := by
  apply E.upper.matrixUnit_injective
  rw [e.upper.matrixUnit, D.baseChange_matrixUnit, E.baseChange_matrixUnit, e.base.matrixUnit,
    e.ambientExtend]

theorem action (g : D.upper.G) : e.upper.group (D.action g) = E.action (e.upper.group g) := by
  apply E.upper.matrixUnit_injective
  rw [e.upper.matrixUnit, D.action_matrixUnit, E.action_matrixUnit, e.upper.matrixUnit,
    e.ambientAction]

theorem norm (g : D.upper.G) : e.upper.group (D.norm g) = E.norm (e.upper.group g) := by
  unfold UnramifiedSimilitudeDatum.norm
  rw [e.degree]
  exact orderedNorm_hom e.upper.group.toMulEquiv.toMonoidHom _ _ e.action _ _

private theorem norm_iff (g : D.base.G) (x : D.upper.G) :
    D.IsNormOf g x ↔ D.upper.IsStablyConjugate (D.baseChange g) (D.norm x) := by
  unfold UnramifiedSimilitudeDatum.IsNormOf SimilitudeModel.IsStablyConjugate
  rw [D.norm_multiplier]
  refine and_congr_left fun _ => ?_
  have hi : Function.Injective (Units.map (algebraMap F D.extension.L).toMonoidHom) := by
    intro a b h
    obtain ⟨i⟩ := D.extension.nonempty
    exact Units.ext ((algebraMap F (D.extension.B i)).injective (congrFun (congrArg Units.val h) i))
  exact hi.eq_iff.symm

theorem isNormOf (g : D.base.G) (x : D.upper.G) :
    E.IsNormOf (e.base.group g) (e.upper.group x) ↔ D.IsNormOf g x := by
  rw [norm_iff, norm_iff, ← e.baseChange, ← e.norm, e.upper.stable]

end SimilitudeDatumEquiv

namespace ModelCopy

variable {S T : Type*} [CommRing S] [CommRing T] [TopologicalSpace S] [TopologicalSpace T]
  (M : SimilitudeModel.{u,v} S n) (e : T ≃+* S) (he : Continuous e) (he' : Continuous e.symm)
  (Y : ∀ i, Copy.{v,s} (M.unitary.B i))

def coordinates : SimilitudeCoordinateEquiv (model M e he he' Y) M where
  mult := e
  contMult := he
  contMult' := he'
  coeff := product Y
  contCoeff := continuous_product Y
  contCoeff' := continuous_product_symm Y
  scalar := product_scalar M e he he' Y
  conjugation := product_conjugation M.unitary Y
  index := Equiv.ulift.symm
  component w := (Y w).equiv
  contComponent w := (Y w).continuous
  contComponent' w := (Y w).continuous_symm
  eval _ _ := rfl

/-- A copied datum is equivalent to the original one. -/
def equivalence (X : Copy.{r,s} F) (D : UnramifiedSimilitudeDatum.{u,v,w,z,a,b,r} F n)
    (A : ∀ i, Copy.{b,s} (D.extension.B i)) (B : ∀ i, Copy.{v,s} (D.base.unitary.B i))
    (C : ∀ i, Copy.{w,s} (D.upper.unitary.B i)) :
    SimilitudeDatumEquiv (datum X D A B C) D where
  base := coordinates D.base X.equiv X.continuous X.continuous_symm B
  upper := coordinates D.upper (multiplier X D.extension A) (continuous_product A)
    (continuous_product_symm A) C
  degree := rfl
  generator _ := (multiplier X D.extension A).apply_symm_apply _
  extend := extend_apply X D A B C

end ModelCopy
end Langlands.BaseChange.Unitary
