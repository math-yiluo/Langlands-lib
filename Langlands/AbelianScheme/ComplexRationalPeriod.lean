import Langlands.AbelianScheme.ComplexAdelicPeriod
import Langlands.AbelianScheme.ComplexCoordinateDifferential

/-! # Naturality of periods for rational homomorphisms -/

noncomputable section

open CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Langlands.AbelianScheme.ComplexExponentialSystem

open Global
open TensorProduct.AlgebraTensorModule

local notation "P" => (fun _ : ℕ => True)
local notation "Af" => FiniteAdeles ℚ

variable (u : ComplexExponentialSystem) {A B C : AbelianScheme ComplexBase}

@[simp] theorem periodMap_add (f g : A ⟶ B) :
    u.periodMap (f + g) = u.periodMap f + u.periodMap g := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change u.coordinateDifferential (f + g) x =
    u.coordinateDifferential f x + u.coordinateDifferential g x
  exact LinearMap.congr_fun (u.coordinateDifferential_add f g) x.val

@[simp] theorem periodMap_id :
    u.periodMap (𝟙 A) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change u.coordinateDifferential (𝟙 A) x = x.val
  simp [ComplexExponentialSystem.coordinateDifferential]

theorem periodMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    u.periodMap (f ≫ g) = (u.periodMap g).comp (u.periodMap f) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change u.coordinateDifferential (f ≫ g) x =
    u.coordinateDifferential g (u.coordinateDifferential f x)
  exact LinearMap.congr_fun (u.coordinateDifferential_comp f g) x.val

/-- The effect of an actual rational homomorphism on rational periods. -/
def rationalPeriodMap : Hom0 A B →ₗ[ℚ]
    ((ℚ ⊗[ℤ] (u.obj A).periodLattice) →ₗ[ℚ] (ℚ ⊗[ℤ] (u.obj B).periodLattice)) :=
  ((LinearMap.baseChangeHom ℤ ℚ _ _).comp
    ({ toFun := u.periodMap
       map_zero' := by
         have h := u.periodMap_add (0 : A ⟶ B) 0
         rw [zero_add] at h
         exact (add_left_cancel ((add_zero (u.periodMap (0 : A ⟶ B))).trans h)).symm
       map_add' := u.periodMap_add } :
      (A ⟶ B) →+ ((u.obj A).periodLattice →ₗ[ℤ] (u.obj B).periodLattice)).toIntLinearMap).liftBaseChange ℚ

@[simp] theorem rationalPeriodMap_tmul (q : ℚ) (f : A ⟶ B) :
    u.rationalPeriodMap (q ⊗ₜ[ℤ] f) = q • (u.periodMap f).baseChange ℚ :=
  rfl

@[simp] theorem rationalPeriodMap_id :
    u.rationalPeriodMap (id0 A) = LinearMap.id := by
  simp [id0, Rationalization.identity]

theorem rationalPeriodMap_comp (f : Hom0 A B) (g : Hom0 B C) :
    u.rationalPeriodMap (comp0 A B C f g) = (u.rationalPeriodMap g).comp (u.rationalPeriodMap f) := by
  induction f using TensorProduct.inductionOn with
  | tmul q f =>
    induction g using TensorProduct.inductionOn with
    | tmul r g =>
      simp [periodMap_comp, LinearMap.baseChange_comp, LinearMap.smul_comp,
        LinearMap.comp_smul, smul_smul, mul_comm q r]
    | add f₁ f₂ h₁ h₂ =>
      simp [map_add, h₁, h₂, LinearMap.add_comp]
  | add f₁ f₂ h₁ h₂ =>
    simp [map_add, LinearMap.add_apply, h₁, h₂, LinearMap.comp_add]

/-- The original rational endomorphism algebra acts on rational periods. -/
def rationalPeriodEndAction (A : AbelianScheme ComplexBase) :
    End0 A →ₐ[ℚ] Module.End ℚ (ℚ ⊗[ℤ] (u.obj A).periodLattice) where
  toFun f := u.rationalPeriodMap f.asHom
  map_one' := u.rationalPeriodMap_id
  map_mul' f g := u.rationalPeriodMap_comp g.asHom f.asHom
  map_zero' := map_zero _
  map_add' f g := map_add u.rationalPeriodMap f.asHom g.asHom
  commutes' q := by
    change u.rationalPeriodMap (algebraMap ℚ (End0 A) q).asHom = _
    rw [Rationalization.algebraMap_eq]
    change u.rationalPeriodMap (q ⊗ₜ[ℤ] 𝟙 A) = _
    simp [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id]

/-- Equivariance of the finite-adelic period comparison for the original
rational homomorphism action on the actual finite-adelic Tate module. -/
theorem adelicRationalPeriodEquiv_naturality
    (h : RationalProfiniteIntegerAdeleComparison) (f : Hom0 A B)
    (x : Af ⊗[ℚ] (ℚ ⊗[ℤ] (u.obj A).periodLattice)) :
    Tate.rationalHomMap complexTest P f ((u.obj A).adelicRationalPeriodEquiv h x) =
      (u.obj B).adelicRationalPeriodEquiv h ((u.rationalPeriodMap f).baseChange Af x) := by
  let := Tate.finiteAdeleModule A complexTest P h
  let := Tate.finiteAdeleModule B complexTest P h
  induction f using TensorProduct.inductionOn with
  | tmul q f =>
    simp only [rationalPeriodMap_tmul, Tate.rationalHomMap_tmul, LinearMap.baseChange_smul,
      LinearMap.smul_apply]
    rw [LinearMapClass.map_smul_of_tower]
    apply congrArg (q • ·)
    rw [LinearMap.baseChange_baseChange]
    simpa [ComplexExponential.adelicRationalPeriodEquiv] using
      u.adelicPeriodEquiv_naturality h f
        (cancelBaseChange ℤ ℚ Af Af (u.obj A).periodLattice x)
  | add f g hf hg =>
    simp only [map_add, LinearMap.add_apply, LinearMap.baseChange_add, hf, hg]

end Langlands.AbelianScheme.ComplexExponentialSystem
