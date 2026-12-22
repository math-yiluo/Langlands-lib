import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitLog
import Langlands.GroupScheme.Rational.PointTopology

/-! # Rational-character heights and the smooth spectral parameter -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.AlgebraicGeometry.PointTopology GroupScheme
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {K : Type w} [RCLike K] (M : GroupScheme (Spec (CommRingCat.of K)))

/-- The natural logarithmic height on rational points, tested against every rational character. -/
def archHeight : rationalPoints M →* Multiplicative (rationalCharacters M →+ ℝ) where
  toFun z := Multiplicative.ofAdd
    { toFun χ := Real.log (localAbs (rationalCharacterEval χ z : K))
      map_zero' := by simp [rationalCharacterEval_zero, localAbs]
      map_add' χ ψ := by
        rw [rationalCharacterEval_add, Units.val_mul, localAbs_mul,
          Real.log_mul (localAbs_pos _).ne' (localAbs_pos _).ne'] }
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext χ
    change Real.log (localAbs (rationalCharacterEval χ 1 : K)) = 0
    simp [localAbs]
  map_mul' z y := by
    apply Multiplicative.toAdd.injective
    ext χ
    change Real.log (localAbs (rationalCharacterEval χ (z * y) : K)) =
      Real.log (localAbs (rationalCharacterEval χ z : K)) +
      Real.log (localAbs (rationalCharacterEval χ y : K))
    rw [map_mul, Units.val_mul, localAbs_mul, Real.log_mul (localAbs_pos _).ne' (localAbs_pos _).ne']

theorem exp_archHeight (z : rationalPoints M) (χ : rationalCharacters M) :
    Real.exp ((archHeight M z).toAdd χ) = localAbs (rationalCharacterEval χ z : K) :=
  Real.exp_log (localAbs_pos _)

/-- Pairing with complex parameters, with the scalar tensor factor first. -/
def archPairing (z : rationalPoints M) : ℂ ⊗[ℤ] rationalCharacters M →ₗ[ℂ] ℂ :=
  AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℂ (rationalCharacters M →ₗ[ℤ] ℂ)
    (Complex.ofRealHom.toAddMonoidHom.comp (archHeight M z).toAdd).toIntLinearMap)

theorem archPairing_tmul (z : rationalPoints M) (s : ℂ) (χ : rationalCharacters M) :
    archPairing M z (s ⊗ₜ[ℤ] χ) = s * ((archHeight M z).toAdd χ : ℂ) := rfl

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R}

variable [IsAffine M.X.left]

local instance archPointTopology : TopologicalSpace (rationalPoints M) := rationalPointTopology K M.X

variable (f : P.leviSubgroup →ₜ* rationalPoints M)

/-- Pull a rational character back to a real weight on the smooth split part. -/
def rationalWeight (χ : rationalCharacters M) : Module.Dual ℝ P.splitPart :=
  characterWeight ((rationalCharacterEval χ).comp f.toMonoidHom)
    ((continuous_rationalCharacterEval M χ).comp f.continuous)

theorem archHeight_eq (z : P.leviSubgroup) (χ : rationalCharacters M) :
    (archHeight M (f z)).toAdd χ = rationalWeight M f χ (P.splitCoord z) :=
  log_character_splitCoord ((rationalCharacterEval χ).comp f.toMonoidHom)
    ((continuous_rationalCharacterEval M χ).comp f.continuous) z

/-- Integral weight map with values in the complex dual. -/
def rationalComplexWeight : rationalCharacters M →ₗ[ℤ] P.ComplexDual :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun χ => ParabolicPair.ComplexDual.ofReal P (rationalWeight M f χ)
      map_zero' := by
        apply LinearMap.ext
        intro X
        change ((rationalWeight M f 0 X : ℝ) : ℂ) = 0
        rw [← P.splitCoord_splitPartExp X, ← archHeight_eq, map_zero, Complex.ofReal_zero]
      map_add' := by
        intro χ ψ
        apply LinearMap.ext
        intro X
        change ((rationalWeight M f (χ + ψ) X : ℝ) : ℂ) =
          (rationalWeight M f χ X : ℂ) + (rationalWeight M f ψ X : ℂ)
        rw [← P.splitCoord_splitPartExp X, ← archHeight_eq, ← archHeight_eq, ← archHeight_eq,
          map_add, Complex.ofReal_add] }

/-- Complex scalar extension of the weight map for smooth induction. -/
def archParameter : ℂ ⊗[ℤ] rationalCharacters M →ₗ[ℂ] P.ComplexDual :=
  AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℂ (rationalCharacters M →ₗ[ℤ] P.ComplexDual)
    (rationalComplexWeight M f))

theorem archParameter_tmul (s : ℂ) (χ : rationalCharacters M) (X : P.splitPart) :
    archParameter M f (s ⊗ₜ[ℤ] χ) X = s * (rationalWeight M f χ X : ℂ) := rfl

theorem archParameter_splitCoord (z : P.leviSubgroup) (lam : ℂ ⊗[ℤ] rationalCharacters M) :
    archParameter M f lam (P.splitCoord z) = archPairing M (f z) lam := by
  induction lam using TensorProduct.inductionOn with
  | tmul s χ => rw [archParameter_tmul, archPairing_tmul, archHeight_eq]
  | add a b ha hb =>
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) ha hb

namespace WeylLift
variable (g : G) (h : P.splitPart.map (R.ad g) = Q.splitPart)

/-- Use the same algebraic Levi, with its point map transported by the representative. -/
def pullPoints : Q.leviSubgroup →ₜ* rationalPoints M where
  toMonoidHom := f.toMonoidHom.comp (fullLevi g h).toMulEquiv.toMonoidHom
  continuous_toFun := f.continuous.comp (fullLevi g h).continuous

theorem archParameter_pull (lam : ℂ ⊗[ℤ] rationalCharacters M) :
    archParameter M (pullPoints M f g h) lam = (ofSplit g h).parameter (archParameter M f lam) := by
  apply LinearMap.ext
  intro X
  change archParameter M (pullPoints M f g h) lam X = archParameter M f lam ((ofSplit g h).split X)
  rw [← Q.splitCoord_splitPartExp X, ← splitCoord_fullLevi, archParameter_splitCoord,
    archParameter_splitCoord]
  rfl

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
