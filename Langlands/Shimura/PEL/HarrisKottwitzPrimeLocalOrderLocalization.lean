import Langlands.AbelianScheme.LieOrderBaseChange
import Langlands.AbelianScheme.PrimeToP
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIntegerOrder
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Localization of the Harris–Kottwitz integer order -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.AbelianScheme
open Langlands.PrimeLocalIntegers
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)

local instance : Module ℤ (PrimeLocalIntegers p) := Algebra.toModule
local instance : Module ℤ Dat.integerOrder := Algebra.toModule
local instance : Module ℤ Dat.order := Algebra.toModule

local instance : SMul ℤ (PrimeLocalIntegers p) := Algebra.toSMul
local instance : SMul ℤ Dat.order := Algebra.toSMul

local instance : IsScalarTower ℤ (PrimeLocalIntegers p) Dat.order :=
  IsScalarTower.of_algebraMap_eq (R := ℤ) (S := PrimeLocalIntegers p) (A := Dat.order)
    fun z => by simp only [eq_intCast, map_intCast]

/-- Localizing the integer order at `p` recovers the given prime-local order. -/
def integerOrderLocalization :
    PrimeLocalIntegers p ⊗[ℤ] Dat.integerOrder ≃ₐ[PrimeLocalIntegers p] Dat.order := by
  let M := (Ideal.span {(p : ℤ)}).primeCompl
  let f := Dat.integerOrderInclusion.toIntAlgHom.toLinearMap
  letI : IsLocalizedModule M f :=
    { map_units := fun d => by
        rw [← (Algebra.lsmul ℤ (A := PrimeLocalIntegers p) ℤ Dat.order).commutes]
        exact (IsLocalization.map_units (PrimeLocalIntegers p) d).map _
      surj := fun a => by
        obtain ⟨d, hd⟩ := Dat.exists_int_multiple_mem_integerOrder (a : A) a.prop
        exact ⟨(⟨_, hd⟩, d), Subtype.ext rfl⟩
      exists_of_eq := fun h => ⟨1, congrArg _ (Dat.integerOrderInclusion_injective h)⟩ }
  let e := (IsLocalizedModule.isBaseChange M (PrimeLocalIntegers p) f).equiv
  let F : PrimeLocalIntegers p ⊗[ℤ] Dat.integerOrder →ₐ[PrimeLocalIntegers p] Dat.order :=
    Algebra.TensorProduct.lift (Algebra.ofId (PrimeLocalIntegers p) Dat.order)
      Dat.integerOrderInclusion.toIntAlgHom (fun r a => Algebra.commutes r _)
  have h : F.toLinearMap = e.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r a
    change F (r ⊗ₜ[ℤ] a) = e (r ⊗ₜ[ℤ] a)
    rw [IsBaseChange.equiv_tmul, Algebra.smul_def]
    rfl
  exact AlgEquiv.ofBijective F (show Function.Bijective F.toLinearMap by rw [h]; exact e.bijective)

/-- The localization map acts on pure tensors by scalar multiplication of the inclusion. -/
@[simp] theorem integerOrderLocalization_tmul (r : PrimeLocalIntegers p) (a : Dat.integerOrder) :
    Dat.integerOrderLocalization (r ⊗ₜ[ℤ] a) = r • Dat.integerOrderInclusion a := by
  change algebraMap (PrimeLocalIntegers p) Dat.order r * Dat.integerOrderInclusion a = _
  exact (Algebra.smul_def r _).symm

/-- Linear maps out of the local order agree if their restrictions to the integer order agree. -/
theorem integerOrderLinearMap_ext {V : Type v} [AddCommMonoid V] [Module (PrimeLocalIntegers p) V]
    {f g : Dat.order →ₗ[PrimeLocalIntegers p] V}
    (h : ∀ a, f (Dat.integerOrderInclusion a) = g (Dat.integerOrderInclusion a)) : f = g := by
  apply LinearMap.ext
  intro b
  obtain ⟨d, hd⟩ := Dat.exists_int_multiple_mem_integerOrder (b : A) b.prop
  let a : Dat.integerOrder := ⟨_, hd⟩
  have ha : Dat.integerOrderInclusion a =
      algebraMap ℤ (PrimeLocalIntegers p) (d : ℤ) • b := by
    apply Subtype.ext
    rw [SetLike.val_smul, eq_intCast, Int.cast_smul_eq_zsmul]
    rfl
  have he := h a
  rw [ha, map_smul, map_smul] at he
  exact (IsLocalization.map_units (PrimeLocalIntegers p) d).smul_left_cancel.mp he

variable {S T : Scheme.{u}} (B : AbelianScheme S)

local instance : SMul ℤ (EndP p B) := Algebra.toSMul

local instance : IsScalarTower ℤ (PrimeLocalIntegers p) (EndP p B) :=
  IsScalarTower.of_algebraMap_eq (R := ℤ) (S := PrimeLocalIntegers p) (A := EndP p B)
    fun z => by simp only [eq_intCast, map_intCast]

/-- An actual action of the integer order extends to the given order after localizing at `p`. -/
def localizedIntegerOrderAction (a : Dat.integerOrder →+* CategoryTheory.End B) :
    Dat.order →ₐ[PrimeLocalIntegers p] EndP p B :=
  let g : Dat.integerOrder →ₐ[ℤ] EndP p B :=
    { (endToEndP p B).comp a with
      commutes' := fun z => by
        simp only [eq_intCast]
        exact map_intCast ((endToEndP p B).comp a) z }
  (Algebra.TensorProduct.lift (Algebra.ofId (PrimeLocalIntegers p) (EndP p B)) g
    (fun r _ => Algebra.commutes r _)).comp
      Dat.integerOrderLocalization.symm.toAlgHom

@[simp] theorem localizedIntegerOrderAction_apply_inclusion
    (a : Dat.integerOrder →+* CategoryTheory.End B) (x : Dat.integerOrder) :
    Dat.localizedIntegerOrderAction B a (Dat.integerOrderInclusion x) = endToEndP p B (a x) := by
  have h := Dat.integerOrderLocalization_tmul 1 x
  rw [one_smul] at h
  rw [← h]
  simp only [localizedIntegerOrderAction, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.symm_apply_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.coe_mk,
    RingHom.comp_apply]

/-- On each lifted local basis element the actual action gives the corresponding unit multiple. -/
theorem localizedIntegerOrderAction_basisLift
    (a : Dat.integerOrder →+* CategoryTheory.End B) (k : Fin Dat.rank) :
    homToHomP p (a (Dat.integerOrderBasisLift k)).asHom =
      (Dat.integerOrderBasisUnit k : PrimeLocalIntegers p) •
        ((Dat.localizedIntegerOrderAction B a) (Dat.basis k)).asHom := by
  change (endToEndP p B (a (Dat.integerOrderBasisLift k))).asHom = _
  rw [← Dat.localizedIntegerOrderAction_apply_inclusion,
    Dat.integerOrderInclusion_basisLift, map_smul]
  rfl

/-- Extension of an actual action to the local order commutes with arbitrary base change. -/
theorem localizedIntegerOrderAction_baseChange (b : T ⟶ S)
    (a : Dat.integerOrder →+* CategoryTheory.End B) :
    (baseChangeEndP p b B).comp (Dat.localizedIntegerOrderAction B a) =
      Dat.localizedIntegerOrderAction ((baseChange b).obj B) ((baseChangeEnd b B).comp a) := by
  apply AlgHom.toLinearMap_injective
  apply Dat.integerOrderLinearMap_ext
  intro x
  change baseChangeEndP p b B (Dat.localizedIntegerOrderAction B a (Dat.integerOrderInclusion x)) =
    Dat.localizedIntegerOrderAction ((baseChange b).obj B) ((baseChangeEnd b B).comp a)
      (Dat.integerOrderInclusion x)
  simp [baseChangeEnd_apply]

#print axioms integerOrderLocalization
#print axioms integerOrderLocalization_tmul
#print axioms integerOrderLinearMap_ext
#print axioms localizedIntegerOrderAction
#print axioms localizedIntegerOrderAction_apply_inclusion
#print axioms localizedIntegerOrderAction_basisLift
#print axioms localizedIntegerOrderAction_baseChange

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
