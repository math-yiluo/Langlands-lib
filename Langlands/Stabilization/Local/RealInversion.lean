import Langlands.Global.AdelicFunctoriality.Isomorphism
import Langlands.Global.Adelic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-! # Idèle class characters for the inversion action at a real place -/

noncomputable section
namespace Langlands.Stabilization.Local.RealInversion

open Langlands.Global Global.AdelicFunctoriality NumberField

universe u

/-- The single-place inclusion in complex coordinates. -/
def atComplex {E : Type u} [Field E] [NumberField E] {w : NumberField.InfinitePlace E}
    (hw : w.IsComplex) : ℂˣ →ₜ* IdeleClasses E :=
  (infiniteClassInclusion E w).comp
    { toMonoidHom := Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm.toMonoidHom
      continuous_toFun :=
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.continuous.units_map _ }

/-- Complex conjugation on the multiplicative group. -/
def conjugate : ℂˣ →* ℂˣ := Units.map (starRingEnd ℂ).toMonoidHom

/-- The norm viewed inside the idèle classes of the quadratic field. -/
def normProduct {F E : Type u} [Field F] [Field E] [NumberField E] [Algebra F E]
    (σ : E ≃ₐ[F] E) : IdeleClasses E →* IdeleClasses E where
  toFun a := a * ideleClassEquiv σ.toRingEquiv a
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul]
    exact mul_mul_mul_comm a b (ideleClassEquiv σ.toRingEquiv a) (ideleClassEquiv σ.toRingEquiv b)

/-- Compactness of the quotient by norms, injectivity modulo local norms and
extension of every character equivariant for inversion. -/
def Statement : Prop :=
  ∀ {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (w : NumberField.InfinitePlace E) (hw : w.IsRamified F)
    (σ : E ≃ₐ[F] E) (_ : σ ≠ 1),
    IsClosed ((normProduct σ).range : Set (IdeleClasses E)) ∧
    CompactSpace (IdeleClasses E ⧸ (normProduct σ).range) ∧
    (∀ z, atComplex hw.isComplex z ∈ (normProduct σ).range ↔
      ∃ a : ℂˣ, a * conjugate a = z) ∧
    ∀ χ : ℂˣ →ₜ* ℂˣ, (∀ z, χ (conjugate z) = (χ z)⁻¹) →
      ∃ ψ : IdeleClasses E →ₜ* ℂˣ, ψ.comp (atComplex hw.isComplex) = χ ∧
        ∀ a, ψ (ideleClassEquiv σ.toRingEquiv a) = (ψ a)⁻¹

end Langlands.Stabilization.Local.RealInversion
