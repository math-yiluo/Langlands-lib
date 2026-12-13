import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPWeil
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalDualWitnessPullback
import Mathlib.LinearAlgebra.Dual.BaseChange

/-! # Rational duality in a virtual frame -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct nonZeroDivisors
namespace Langlands.Shimura.PEL.KottwitzPointCount

section
variable {O : Type} [CommRing O] [IsDomain O] (L : Type) [Field L] [Algebra O L]
    {V N : Type} [AddCommGroup V] [Module O V] [Module.Free O V] [Module.Finite O V]
    [AddCommGroup N] [Module O N]

/-- Extend a comparison of the integral dual with a second module. -/
def extendDualLift (e : Module.Dual O V ≃ₗ[O] N) :
    Module.Dual L (L ⊗[O] V) ≃ₗ[L] L ⊗[O] N :=
  (TensorProduct.isBaseChange O V L).toDualBaseChange.symm.trans (LinearEquiv.baseChange O L _ _ e)

omit [IsDomain O] in
theorem extendDualLift_baseChange (e : Module.Dual O V ≃ₗ[O] N) (l : Module.Dual O V) :
    extendDualLift L e (Module.Dual.baseChange L l) = 1 ⊗ₜ[O] e l := by
  have h : Module.Dual.baseChange L l =
      (TensorProduct.isBaseChange O V L).toDualBaseChange (1 ⊗ₜ[O] l) := by
    apply (TensorProduct.isBaseChange O V L).algHom_ext
    intro x
    rw [IsBaseChange.toDualBaseChange_tmul, one_mul]
    change (l x) • (1 : L) = _
    rw [Algebra.smul_def, mul_one]
  rw [h, extendDualLift, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

theorem exists_scaled_dual [IsFractionRing O L] (φ : Module.Dual L (L ⊗[O] V)) :
    ∃ (a : Lˣ) (l : Module.Dual O V), Module.Dual.baseChange L l = (a : L) • φ := by
  let j := TensorProduct.mk O L (Module.Dual O V) 1
  let : IsLocalizedModule O⁰ j := IsLocalization.tensorProduct_isLocalizedModule O⁰ L
  let e := (TensorProduct.isBaseChange O V L).toDualBaseChange
  obtain ⟨⟨l, s⟩, hs⟩ := IsLocalizedModule.surj O⁰ j (e.symm φ)
  change (s : O) • e.symm φ = 1 ⊗ₜ[O] l at hs
  refine ⟨Units.mk0 (algebraMap O L s.val) ((map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr
    (nonZeroDivisors.ne_zero s.property)), l, ?_⟩
  rw [← IsScalarTower.algebraMap_smul L] at hs
  change _ = algebraMap O L s.val • φ
  rw [← show e ((algebraMap O L s.val) • e.symm φ) = algebraMap O L s.val • φ by
        rw [map_smul, LinearEquiv.apply_symm_apply], hs]
  apply (TensorProduct.isBaseChange O V L).algHom_ext
  intro x
  dsimp only [e]
  rw [IsBaseChange.toDualBaseChange_tmul, one_mul]
  change (l x) • (1 : L) = _
  rw [Algebra.smul_def, mul_one]

theorem extendDualLift_comp [IsFractionRing O L] (e : Module.Dual O V ≃ₗ[O] N)
    (u : V →ₗ[O] V) (w : N →ₗ[O] N) (h : ∀ l, e (l.comp u) = w (e l))
    (φ : Module.Dual L (L ⊗[O] V)) :
    extendDualLift L e (φ.comp (u.baseChange L)) = (w.baseChange L) (extendDualLift L e φ) := by
  obtain ⟨a, l, ha⟩ := exists_scaled_dual L φ
  apply (smul_right_injective _ a.ne_zero)
  dsimp only
  rw [← map_smul, ← map_smul, ← map_smul, ← LinearMap.smul_comp, ← ha]
  have hc : (Module.Dual.baseChange L l).comp (u.baseChange L) =
      Module.Dual.baseChange L (l.comp u) := by
    apply (TensorProduct.isBaseChange O V L).algHom_ext
    intro x
    rfl
  rw [hc, extendDualLift_baseChange, extendDualLift_baseChange, h]
  rfl

end
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {P : Prerequisites.{0}} {B : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} {Δ : VirtualDieudonne p k}

local notation "R" => CommRingCat.of k
local notation "F" => pDivisibleGroupFunctor R p
local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "M" => Δ.realization.obj G
local notation "QW" => FractionRing W

namespace VirtualDieudonne
variable (Δ) {X Y₁ Z : AbelianScheme (Spec (CommRingCat.of k))}

theorem pull_add (f g : Hom0 X Y₁) :
    letI := Δ.charP
    letI := Δ.perfect
    Δ.pull p k X Y₁ (f + g) =
    Δ.pull p k X Y₁ f + Δ.pull p k X Y₁ g := by
  let := Δ.charP
  let := Δ.perfect
  unfold pull virtualTowerMap
  let : (rationalPDivisibleGroupFunctor R p).Additive := by
    unfold rationalPDivisibleGroupFunctor
    infer_instance
  erw [Functor.map_add, map_add]

theorem pull_smul (q : ℚ) (f : Hom0 X Y₁) :
    letI := Δ.charP
    letI := Δ.perfect
    Δ.pull p k X Y₁ (q • f) = (q : QW) • Δ.pull p k X Y₁ f := by
  let := Δ.charP
  let := Δ.perfect
  let a : Hom0 X Y₁ →+ ((Δ.realization.obj (Y₁.pDivisibleGroup p)).RationalSpace →ₗ[QW]
      (Δ.realization.obj (X.pDivisibleGroup p)).RationalSpace) :=
    AddMonoidHom.mk' (Δ.pull p k X Y₁) (pull_add Δ)
  exact map_ratCast_smul a ℚ QW q f

theorem pull_comp (f : Hom0 X Y₁) (g : Hom0 Y₁ Z) :
    letI := Δ.charP
    letI := Δ.perfect
    Δ.pull p k X Z (comp0 X Y₁ Z f g) = (Δ.pull p k X Y₁ f).comp (Δ.pull p k Y₁ Z g) := by
  let := Δ.charP
  let := Δ.perfect
  unfold pull virtualTowerMap
  have h := (rationalPDivisibleGroupFunctor R p).map_comp
    (X := Rationalization.of X) (Y := Rationalization.of Y₁) (Z := Rationalization.of Z) f g
  exact (congrArg (Δ.realization.rationalMap («G» := X.pDivisibleGroup p)
    (H := Z.pDivisibleGroup p)) h).trans (Δ.realization.rationalMap_comp
      (virtualTowerMap p k (X := X) (Y := Y₁) f) (virtualTowerMap p k (X := Y₁) (Y := Z) g))

theorem pull_ofHom (f : X ⟶ Y₁) :
    letI := Δ.charP
    letI := Δ.perfect
    Δ.pull p k X Y₁ (homToHom0 f) =
      (Δ.realization.mapHom _ _ ((F).map f)).val.baseChange QW := by
  let := Δ.charP
  let := Δ.perfect
  unfold pull virtualTowerMap
  erw [rationalPDivisibleGroupFunctor_map_homToHom0, Δ.realization.rationalMap_ofHom]
  rfl

end VirtualDieudonne

namespace VirtualDatum
variable (i : (Y.dual P).pDivisibleGroup p ≅ (B.pDivisibleGroup p).dual Δ.exactness)

/-- The extension of the Weil lift intertwines rational endomorphisms and their duals. -/
theorem weilDualLift_rational (hi : IsWeilDual (P := P) B Y Δ i) (f : Hom0 B B) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ φ : Module.Dual QW (M).RationalSpace,
      extendDualLift QW (weilDualLift i) (φ.comp (Δ.pull p k B B f)) =
        Δ.pull p k (Y.dual P) (Y.dual P) (Y.rationalMap P Y f)
          (extendDualLift QW (weilDualLift i) φ) := by
  let := Δ.charP
  let := Δ.perfect
  intro φ
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [Δ.pull_add, map_add, Δ.pull_add, LinearMap.comp_add, map_add, hx, hy,
      LinearMap.add_apply]
  | tmul q f =>
    have hq : q ⊗ₜ[ℤ] f = q • homToHom0 f := by
      rw [homToHom0_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hq, map_smul, Δ.pull_smul, Δ.pull_smul, LinearMap.comp_smul, map_smul,
      LinearMap.smul_apply, DualWitness.rationalMap_ofHom, Δ.pull_ofHom, Δ.pull_ofHom]
    exact congrArg (fun z => (q : QW) • z) (extendDualLift_comp QW (weilDualLift i)
      (Δ.realization.mapHom G G ((F).map f)).val
      (Δ.realization.mapHom Gd Gd ((F).map (Y.map P Y f))).val (weilDualLift_comp i hi f) φ)

end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
