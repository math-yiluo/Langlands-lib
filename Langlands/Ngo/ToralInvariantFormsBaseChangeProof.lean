import Langlands.Ngo.ToralInvariantFormsBaseChange
import Langlands.Ngo.ToralDifferentialProof
import Langlands.Ngo.ToralInvariantFormsProof
import Langlands.Ngo.ToralPolynomialityProof
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.LinearAlgebra.InvariantsBaseChangeProof

/-! # Specialization of the invariant differential basis and its Jacobian -/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

universe u v w z t s

namespace Langlands.Ngo

section
variable (k : Type u) [Field k] {ι : Type v} {X : Type w} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)
  {B : Type t} [CommRing B] [Algebra k B] (a : toralInvariants k P →ₐ[k] B)

theorem toralSpecializeForm_add (ω η : toralForms k X (toralAlgebra k X)) :
    toralSpecializeForm k P a (ω + η) = toralSpecializeForm k P a ω + toralSpecializeForm k P a η := by
  simp only [toralSpecializeForm, TensorProduct.tmul_add, map_add]

/-- Each coefficient of a form specializes along the right inclusion. -/
theorem toralSpecializeForm_repr {σ : Type*} (L : Module.Basis σ ℤ X)
    (ω : toralForms k X (toralAlgebra k X)) (j : σ) :
    letI := a.toRingHom.toAlgebra
    ((L.baseChange k).baseChange (toralAlgebraAt k P a)).repr (toralSpecializeForm k P a ω) j =
      Algebra.TensorProduct.includeRight (R := toralInvariants k P) (A := B)
        (((L.baseChange k).baseChange (toralAlgebra k X)).repr ω j) := by
  let alg := a.toRingHom.toAlgebra
  let tower : IsScalarTower k (toralInvariants k P) B :=
    IsScalarTower.of_algebraMap_eq fun x => (a.commutes x).symm
  induction ω using TensorProduct.inductionOn with
  | tmul f v =>
    rw [toralSpecializeForm_tmul, Module.Basis.baseChange_repr_tmul,
      Module.Basis.baseChange_repr_tmul, Algebra.TensorProduct.includeRight_apply,
      TensorProduct.tmul_smul]
  | add ω η hω hη =>
    rw [toralSpecializeForm_add, LinearEquiv.map_add, Finsupp.add_apply, hω, hη, LinearEquiv.map_add,
      Finsupp.add_apply, map_add]

/-- Reassociation restricts to an equivalence on fixed forms when the order is a unit. -/
theorem toralInvariantFormsAt_equiv [Finite P.weylGroup] (h : IsUnit (Nat.card P.weylGroup : k)) :
    letI := a.toRingHom.toAlgebra
    ∃ e : B ⊗[toralInvariants k P] toralInvariantForms k P ≃ₗ[B] toralInvariantFormsAt k P a,
      ∀ ω : toralInvariantForms k P,
        (e (1 ⊗ₜ[toralInvariants k P] ω)).val = toralSpecializeForm k P a ω.val := by
  let alg := a.toRingHom.toAlgebra
  let tower : IsScalarTower k (toralInvariants k P) B :=
    IsScalarTower.of_algebraMap_eq fun x => (a.commutes x).symm
  have hC : IsUnit (Nat.card P.weylGroup : toralInvariants k P) := by
    simpa only [map_natCast] using h.map (algebraMap k (toralInvariants k P))
  let e := (assoc k (toralInvariants k P) B B (toralAlgebra k X) (k ⊗[ℤ] X)).symm
  have he (g : P.weylGroup) (r : B) (ω : toralForms k X (toralAlgebra k X)) :
      toralFormActionAt k P a g (e (r ⊗ₜ[toralInvariants k P] ω)) =
        e (r ⊗ₜ[toralInvariants k P] toralFormAction k P g ω) := by
    induction ω using TensorProduct.inductionOn with
    | tmul f v => rfl
    | add ω η hω hη => simp only [TensorProduct.tmul_add, map_add, hω, hη]
  have hbase := Langlands.LinearAlgebra.invariantsBaseChange (toralInvariants k P) B
    P.weylGroup (toralForms k X (toralAlgebra k X)) (toralForms k X (toralAlgebraAt k P a))
    (toralFormAction k P) (toralFormActionAt k P a)
  obtain ⟨f, hf⟩ := hbase e hC he
  exact ⟨f, fun ω => hf 1 ω⟩

end

theorem toralInvariantFormsBaseChange_of (hpoly : ToralPolynomialityStatement.{u,v,w,z})
    (horder : WeylOrderUnitStatement.{u,v,w,z}) (hbasis : ToralInvariantFormsStatement.{u,v,w,z}) :
    ToralInvariantFormsBaseChangeStatement.{u,v,w,z,t,s} := by
  intro k _ ι _ X Y _ _ _ _ _ _ P _ b h
  refine ⟨hpoly k ι X Y P b h, ?_⟩
  intro F B _ _ a
  let alg := a.toRingHom.toAlgebra
  constructor
  · obtain ⟨hfin, hunit⟩ := horder k ι X Y P b h
    obtain ⟨e, he⟩ := toralInvariantFormsAt_equiv k P a hunit
    obtain ⟨d, hd⟩ := hbasis k ι X Y P b h F
    refine ⟨(d.baseChange B).map e, fun i => ?_⟩
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, he, hd]
    rfl
  · intro L
    let M := toralFormRows k L (F.differentialAt a)
    have hM (i j) : M i j = (Algebra.TensorProduct.includeRight
        (R := toralInvariants k P) (A := B) ((toralCoordinates k L).symm
          (MvPolynomial.pderiv j (F.polynomial L i)))) := by
      have hij := (toralDifferential_spec k ι X Y P F i).2 L j
      rw [← hij, AlgEquiv.symm_apply_apply]
      exact toralSpecializeForm_repr k P a L (F.differential i) j
    refine ⟨hM, ?_⟩
    intro D _ _ _ _ x hx
    let y := x.comp (toralCoordinates k L).symm.toAlgHom
    have heval (i j) : toralLiftEval a x hx (M i j) = y (MvPolynomial.pderiv j (F.polynomial L i)) := by
      rw [hM, Algebra.TensorProduct.includeRight_apply, toralLiftEval_tmul, map_one, one_mul]
      rfl
    refine ⟨heval, ?_⟩
    change (M.map (toralLiftEval a x hx)).det = y (F.jacobian L)
    rw [ToralGenerators.jacobian, polynomialJacobian, AlgHom.map_det]
    exact congrArg Matrix.det (Matrix.ext heval)

/-- Specialize the differential basis and evaluate its determinant at any lift. -/
theorem toralInvariantFormsBaseChange : ToralInvariantFormsBaseChangeStatement.{u,v,w,z,t,s} :=
  toralInvariantFormsBaseChange_of toralPolynomiality weylOrderUnit toralInvariantForms_basis

end Langlands.Ngo
