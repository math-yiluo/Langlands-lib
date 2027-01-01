import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit

/-! # The determinant on the quotient by the ambient torus -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor
open SimultaneousTransfer Module

universe u

namespace TorusDeterminant
variable {F V T : Type u} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup T] [Module F T] (a : End F V) (b : End F T) (i : T →ₗ[F] V)

/-- Displacement in the sign convention of KS §4.5, on the quotient by the
image of the entire invariant subspace. -/
def displacement (h : ∀ x, a (i x) = i (b x)) : End F (V ⧸ LinearMap.range i) :=
  (LinearMap.range i).mapQ (LinearMap.range i) (a - LinearMap.id) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨b x - x, by rw [map_sub, LinearMap.sub_apply, LinearMap.id_apply, h]⟩)

end TorusDeterminant

/-- When every fixed direction lies in the invariant subspace, the moving
quotient determinant factors into the moving subspace determinant and the
signed determinant on the quotient. -/
def TorusDeterminantStatement : Prop :=
  ∀ {F V T : Type u} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup T] [Module F T] [FiniteDimensional F T]
    (a : End F V) (b : End F T) (i : T →ₗ[F] V) (h : ∀ x, a (i x) = i (b x)),
    Function.Injective i → LinearMap.ker (LinearMap.id - a) ≤ LinearMap.range i →
    let d := LinearMap.det (TorusDeterminant.displacement a b i h)
    let n := finrank F (V ⧸ LinearMap.range i)
    movingDet a = movingDet b * ((-1 : F) ^ n * d) ∧
      ∀ v : AbsoluteValue F ℝ, v (movingDet a) = v (movingDet b) * v d

end Langlands.Endoscopy.TwistedTransferFactor
