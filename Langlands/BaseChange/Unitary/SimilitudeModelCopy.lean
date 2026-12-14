import Langlands.LocalField.SmallCopy
import Langlands.BaseChange.Unitary.SimilitudeLeviProductCoordinates

/-! # Changing the universe of a similitude model -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
open Langlands.GeneralLinear Langlands.Shimura Langlands.LocalField Topology
namespace Langlands.BaseChange.Unitary.ModelCopy
universe s u v r t

section Fields
variable {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (X : Copy.{u,s} F)

private def fixedEquiv (a : X.K ≃+* X.K) (b : F ≃+* F)
    (h : ∀ x, X.equiv (a x) = b (X.equiv x)) : fixedField a ≃+* fixedField b where
  toFun x := ⟨X.equiv x.val, show b (X.equiv x.val) = X.equiv x.val by
    rw [← h, show a x.val = x.val from x.property]⟩
  invFun x := ⟨X.equiv.symm x.val, show a (X.equiv.symm x.val) = X.equiv.symm x.val by
    apply X.equiv.injective
    rw [h, X.equiv.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext (X.equiv.symm_apply_apply _)
  right_inv x := Subtype.ext (X.equiv.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul X.equiv _ _)
  map_add' x y := Subtype.ext (map_add X.equiv _ _)

theorem quadratic (a : X.K ≃+* X.K) (b : F ≃+* F)
    (h : ∀ x, X.equiv (a x) = b (X.equiv x))
    (hb : IsUnramifiedQuadratic (LocalFieldData.ofInstances F) b) :
    IsUnramifiedQuadratic (LocalFieldData.ofInstances X.K) a := by
  let e := fixedEquiv X a b h
  obtain ⟨hd,π,hπ⟩ := hb
  refine ⟨(Algebra.finrank_eq_of_equiv_equiv e X.equiv (RingHom.ext fun _ => rfl)).trans hd,
    e.symm π, ?_⟩
  rw [← X.valuation_eq]
  exact (congrArg (fun y : fixedField b => (LocalFieldData.ofInstances F).discreteValuation y.val)
    (e.apply_symm_apply π)).trans hπ
end Fields

section Product
variable {I : Type u} {B : I → Type v} [∀ i, Field (B i)] [∀ i, TopologicalSpace (B i)]
    (X : ∀ i, Copy.{v,s} (B i))

/-- The product equivalence from a family of field copies with raised index type. -/
def product : (∀ i : ULift.{s} I, (X i.down).K) ≃+* ∀ i, B i where
  toFun x i := (X i).equiv (x ⟨i⟩)
  invFun x i := (X i.down).equiv.symm (x i.down)
  left_inv _ := funext fun i => (X i.down).equiv.symm_apply_apply _
  right_inv _ := funext fun i => (X i).equiv.apply_symm_apply _
  map_add' _ _ := funext fun i => map_add (X i).equiv _ _
  map_mul' _ _ := funext fun i => map_mul (X i).equiv _ _

theorem continuous_product : Continuous (product X) :=
  continuous_pi fun i => (X i).continuous.comp (continuous_apply (ULift.up.{s} i))

theorem continuous_product_symm : Continuous (product X).symm :=
  continuous_pi fun i => (X i.down).continuous_symm.comp (continuous_apply i.down)

end Product

variable {n : ℕ} (U : UnramifiedUnitaryDatum.{u,v} n)
    (X : ∀ w, Copy.{v,s} (U.B w))

def conjugation (w : ULift.{s} U.W) : (X (U.bar w.down)).K ≃+* (X w.down).K :=
  (X _).equiv.trans ((U.c w.down).trans (X _).equiv.symm)

theorem conjugation_apply (w : ULift.{s} U.W) (x : (X (U.bar w.down)).K) :
    (X w.down).equiv (conjugation U X w x) = U.c w.down ((X _).equiv x) :=
  (X _).equiv.apply_symm_apply _

private theorem cast_commute (i j : ULift.{s} U.W) (h : i = j) (x : (X i.down).K) :
    (X j.down).equiv (RingEquiv.cast (R := fun k : ULift.{s} U.W => (X k.down).K) h x) =
      RingEquiv.cast (R := U.B) (congrArg ULift.down h) ((X i.down).equiv x) := by
  subst h
  rfl

/-- Raise the component and coefficient universes, retaining the standard antidiagonal form. -/
def unitary : UnramifiedUnitaryDatum.{max u s,s} n where
  W := ULift.{s} U.W
  bar w := ⟨U.bar w.down⟩
  bar_involutive w := ULift.ext (U.bar_involutive _)
  B w := (X w.down).K
  charZero w := (X w.down).equiv.toRingHom.charZero
  localData w := LocalFieldData.ofInstances _
  c := conjugation U X
  continuous_c w := (X w.down).continuous_symm.comp ((U.continuous_c w.down).comp (X _).continuous)
  continuous_c_symm w := (X _).continuous_symm.comp ((U.continuous_c_symm w.down).comp (X _).continuous)
  c_involutive x w := by
    apply (X w.down).equiv.injective
    rw [conjugation_apply, conjugation_apply]
    exact U.c_involutive (product X x) w.down
  unramified w h := by
    let h' := congrArg ULift.down h
    apply quadratic (X w.down) _ _ _ (U.unramified w.down h')
    intro x
    rw [RingEquiv.trans_apply, conjugation_apply]
    exact congrArg (U.c w.down) (cast_commute U X w ⟨U.bar w.down⟩ h.symm x)
  J w := permutation n (LocalFieldData.ofInstances (X w.down).K).Integers Fin.revPerm
  J_hermitian w i j := by
    rw [permutation_entry, permutation_entry]
    have hrev : i.rev = j ↔ j.rev = i := Fin.rev_eq_iff.trans eq_comm
    simp only [Fin.revPerm_apply, hrev]
    split <;> simp_all

theorem product_conjugation (x : (unitary U X).Coefficients) :
    product X ((unitary U X).coefficientConjugation x) =
      U.coefficientConjugation (product X x) :=
  funext fun w => conjugation_apply U X ⟨w⟩ _

variable {S : Type r} [CommRing S] [TopologicalSpace S]
  {T : Type t} [CommRing T] [TopologicalSpace T] (C : SimilitudeModel.{u,v} S n)
  (e : T ≃+* S)

/-- Copy the model along a topological ring isomorphism of multiplier algebras. -/
def model (he : Continuous e) (he' : Continuous e.symm)
    (Y : ∀ w, Copy.{v,s} (C.unitary.B w)) : SimilitudeModel.{max u s,s} T n where
  unitary := unitary C.unitary Y
  scalar := (product Y).symm.toRingHom.comp (C.scalar.comp e.toRingHom)
  scalar_closedEmbedding := by
    let a : T ≃ₜ S := ⟨e.toEquiv, he, he'⟩
    let b : (unitary C.unitary Y).Coefficients ≃ₜ C.M :=
      ⟨(product Y).toEquiv, continuous_product Y, continuous_product_symm Y⟩
    exact b.symm.isClosedEmbedding.comp (C.scalar_closedEmbedding.comp a.isClosedEmbedding)
  fixedCoefficients x := by
    refine ((product Y).injective.eq_iff (a := (unitary C.unitary Y).coefficientConjugation x) (b := x)).symm.trans ?_
    rw [product_conjugation, C.fixedCoefficients]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨e.symm z, ?_⟩
      change (product Y).symm (C.scalar (e (e.symm z))) = x
      rw [e.apply_symm_apply, hz]
      exact (product Y).symm_apply_apply x
    · rintro ⟨z, rfl⟩
      exact ⟨e z, ((product Y).apply_symm_apply _).symm⟩
  standardForm w i j := by
    change ((permutation n (LocalFieldData.ofInstances (Y w.down).K).Integers Fin.revPerm).val i j :
      (Y w.down).K) = _
    rw [permutation_entry]
    have hrev : j.rev = i ↔ i.rev = j := Fin.rev_eq_iff.trans eq_comm
    simp only [Fin.revPerm_apply, hrev]
    split <;> simp_all <;> rfl

variable (he : Continuous e) (he' : Continuous e.symm) (Y : ∀ w, Copy.{v,s} (C.unitary.B w))
theorem product_scalar (x : T) :
    product Y ((model C e he he' Y).scalar x) = C.scalar (e x) :=
  (product Y).apply_symm_apply _

end Langlands.BaseChange.Unitary.ModelCopy
