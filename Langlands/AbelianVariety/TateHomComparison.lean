import Langlands.AbelianVariety.TateModuleBridge
import Langlands.AbelianScheme.HomTateInjectiveProof

/-! # Integral Hom comparison for abelian varieties over a field -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory IsAbelianVariety
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.AbelianVariety

open AbelianScheme

variable {k : Type u} [Field k]
variable (A B : Over (Spec (.of k))) [GrpObj A] [GrpObj B]
  [IsAbelianVariety A] [IsAbelianVariety B]

/-- Hom between abelian varieties over a field is finite free over `ℤ`. -/
theorem homFiniteFree : Module.Free ℤ (Hom A B) ∧ Module.Finite ℤ (Hom A B) := by
  obtain ⟨hFree, hFinite⟩ := homFiniteFreeField k (toAbelianScheme A) (toAbelianScheme B)
  let := hFree
  let := hFinite
  let e := (homAbelianSchemeEquiv A B).symm
  exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e⟩

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "I[" X "]" =>
  Tate.PrimeAdic.IntegralAt (toAbelianScheme X) ℓ (Langlands.GroupScheme.toAlgebraicClosure k)

private abbrev homTensorEquiv :=
  (homAbelianSchemeEquiv A B).baseChange ℤ ℤ_[ℓ] _ _

private abbrev tateHomConj :
    (I[A] →ₗ[ℤ_[ℓ]] I[B]) ≃ₗ[ℤ_[ℓ]] (tateModule ℓ A →ₗ[ℤ_[ℓ]] tateModule ℓ B) :=
  LinearEquiv.arrowCongr (tateModuleEquiv A ℓ) (tateModuleEquiv B ℓ)

/-- The extension of the homomorphism action on the package's integral Tate modules. -/
def tateHomComparison :
    ℤ_[ℓ] ⊗[ℤ] Hom A B →ₗ[ℤ_[ℓ]] (tateModule ℓ A →ₗ[ℤ_[ℓ]] tateModule ℓ B) :=
  (tateHomConj A B ℓ).toLinearMap.comp
    ((homTateMap (toAbelianScheme A) (toAbelianScheme B) ℓ).comp
      (homTensorEquiv A B ℓ).toLinearMap)

set_option backward.isDefEq.respectTransparency false in
/-- On pure tensors the comparison acts by the Tate module map and scalar multiplication. -/
theorem tateHomComparison_tmul (a : ℤ_[ℓ]) (f : Hom A B) :
    tateHomComparison A B ℓ (a ⊗ₜ[ℤ] f) = a • tateModuleMap (ℓ := ℓ) f.overHom := by
  change tateHomConj A B ℓ (homTateMap (toAbelianScheme A) (toAbelianScheme B) ℓ
    (a ⊗ₜ[ℤ] homAbelianSchemeEquiv A B f)) = _
  rw [homTateMap_tmul, map_smul]
  refine congrArg (fun g : tateModule ℓ A →ₗ[ℤ_[ℓ]] tateModule ℓ B => a • g) ?_
  apply LinearMap.ext
  intro x
  change tateModuleEquiv B ℓ
    (Tate.PrimeAdic.map (Scheme.specAlgebraicClosure k) ℓ (homAbelianSchemeEquiv A B f)
      ((tateModuleEquiv A ℓ).symm x)) = _
  rw [tateModuleEquiv_map, LinearEquiv.apply_symm_apply]

/-- At an invertible prime the comparison is injective with torsion-free cokernel. -/
theorem tateHomComparison_injective_torsionFree (hℓ : (ℓ : k) ≠ 0) :
    Function.Injective (tateHomComparison A B ℓ) ∧
      Module.IsTorsionFree ℤ_[ℓ] (_ ⧸ (tateHomComparison A B ℓ).range) := by
  let F := homTateMap (toAbelianScheme A) (toAbelianScheme B) ℓ
  let e := homTensorEquiv A B ℓ
  let t := tateHomConj A B ℓ
  obtain ⟨hF, hQuot⟩ :=
    AbelianScheme.homTateInjective k (toAbelianScheme A) (toAbelianScheme B) ℓ hℓ
  refine ⟨t.injective.comp (hF.comp e.injective), ?_⟩
  have hRange : F.range.map t.toLinearMap = (tateHomComparison A B ℓ).range := by
    change F.range.map t.toLinearMap = (t.toLinearMap.comp (F.comp e.toLinearMap)).range
    rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top F
      (LinearMap.range_eq_top.mpr e.surjective)]
  let q := Submodule.Quotient.equiv F.range (tateHomComparison A B ℓ).range t hRange
  let : Module.IsTorsionFree ℤ_[ℓ] (_ ⧸ F.range) := hQuot
  exact Function.Injective.moduleIsTorsionFree q.symm q.symm.injective q.symm.map_smul

end Langlands.AbelianVariety

#print axioms Langlands.AbelianVariety.homFiniteFree
#print axioms Langlands.AbelianVariety.tateHomComparison_tmul
#print axioms Langlands.AbelianVariety.tateHomComparison_injective_torsionFree
