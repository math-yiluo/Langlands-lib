import Langlands.AbelianVariety.FiniteField.RationalFrobeniusIntertwiners
import Langlands.AlgebraicGeometry.FiniteEtale.PointPrecompositionAut
import WeilConjectures.AlgebraicGeometry.GeometricFrobenius

/-! # Finite-field Frobenius as rational prime Tate monodromy -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsAbelianVariety
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option hygiene false

namespace Langlands.AbelianVariety

open AbelianScheme AbelianScheme.Tate.PrimeAdic
open Langlands.AlgebraicGeometry.FiniteEtale

variable {k : Type u} [Field k] [Fintype k]
  (A : AbelianScheme (Spec (.of k))) (ℓ : ℕ) [Fact ℓ.Prime]

local notation "sₖ" => Spec.algebraMap k (AlgebraicClosure k)
local notation "φ" => FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)

private instance : IsAbelianVariety A.X :=
  (isAbelianVariety_iff_geometricallyConnected A.X).mpr
    ⟨A.proper, A.smooth, A.geometricallyConnected⟩

/-- The rational Tate automorphism from the arithmetic Frobenius of the
algebraic closure of a finite field. -/
def rationalTateFrobeniusMonodromy (hℓu : IsUnit (ℓ : Γ(Spec (.of k), ⊤))) :
    Rational A (Scheme.specAlgebraicClosure k) ℓ ≃ₗ[ℚ_[ℓ]]
      Rational A (Scheme.specAlgebraicClosure k) ℓ :=
  rationalMonodromy sₖ (geometricFiberFinite sₖ) torsionFiniteEtale A ℓ
    (primePower_isUnit ℓ hℓu) (galoisToFundamentalGroup φ)

/-- The scheme Frobenius induces the same operator as arithmetic
Frobenius on the rational prime Tate module. -/
theorem rationalTateFrobenius_eq_monodromy
    (hℓ : (ℓ : k) ≠ 0) (hℓu : IsUnit (ℓ : Γ(Spec (.of k), ⊤))) :
    rationalTateFrobenius A ℓ = (rationalTateFrobeniusMonodromy A ℓ hℓu).toLinearMap := by
  have hint : integralTateFrobenius A ℓ =
      (monodromy sₖ (geometricFiberFinite sₖ) torsionFiniteEtale A ℓ
        (primePower_isUnit ℓ hℓu) (galoisToFundamentalGroup φ)).toLinearMap := by
    apply LinearMap.ext
    intro x
    apply (tateModuleEquiv A.X ℓ).injective
    change tateModuleEquiv A.X ℓ (integralTateFrobenius A ℓ x) =
      tateModuleEquiv A.X ℓ (abelianSchemeGaloisRepresentation A.X ℓ hℓ φ x)
    rw [tateModuleEquiv_galois]
    exact (tateModuleEquiv_map ℓ (frobenius A.X) x).trans
      (congrArg (fun (t : Module.End ℤ_[ℓ] (tateModule ℓ A.X)) =>
        t (tateModuleEquiv A.X ℓ x)) tateModuleMap_frobenius_eq_galoisRepresentation)
  exact congrArg (LinearMap.baseChange ℚ_[ℓ]) hint

/-- The loop given by a power of geometric Frobenius acts by the corresponding
inverse arithmetic power. Its inverse induces the positive power of scheme
Frobenius on the rational prime Tate module. -/
theorem rationalMonodromy_inv_pointGeometricFrobenius
    (hℓ : (ℓ : k) ≠ 0) (hℓu : IsUnit (ℓ : Γ(Spec (.of k), ⊤)))
    (m : ℕ) (hfin : ∀ Y : Cover (Spec (.of k)), Finite (Fiber sₖ Y))
    (hfix : (specGeometricFrobenius k ^ m).asIso.hom ≫ sₖ = sₖ) :
    (rationalMonodromy sₖ hfin torsionFiniteEtale A ℓ (primePower_isUnit ℓ hℓu)
      (pointPrecompositionAut (hs := hfin) hfix)⁻¹).toLinearMap =
      rationalTateFrobenius A ℓ ^ m := by
  let σ := FiniteField.geometricFrobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  have hg : pointPrecompositionAut (hs := hfin) hfix =
      galoisToFundamentalGroup (σ ^ m) := by
    apply fundamentalGroup_ext
    intro Y x
    apply Over.OverMorphism.ext
    change ((pointPrecompositionAut (hs := hfin) hfix).asIso.hom.app Y x).left =
      ((galoisToFundamentalGroup (σ ^ m)).asIso.hom.app Y x).left
    rw [pointPrecompositionAut_app_left, galoisToFundamentalGroup_apply,
      Over.comp_left, Scheme.specAlgebraicClosureMap_left, specGeometricFrobenius_pow_hom]
    rfl
  have hg' : pointPrecompositionAut (hs := hfin) hfix =
      (galoisToFundamentalGroup φ ^ m)⁻¹ := by
    rw [hg, show σ = φ⁻¹ from rfl, map_pow, map_inv, inv_pow]
  let τ := (LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp
    (rationalMonodromyRepresentation sₖ hfin torsionFiniteEtale A ℓ (primePower_isUnit ℓ hℓu))
  change τ (pointPrecompositionAut (hs := hfin) hfix)⁻¹ =
    rationalTateFrobenius A ℓ ^ m
  rw [hg', inv_inv, map_pow]
  exact congrArg (fun T => T ^ m) (rationalTateFrobenius_eq_monodromy A ℓ hℓ hℓu).symm

end Langlands.AbelianVariety
