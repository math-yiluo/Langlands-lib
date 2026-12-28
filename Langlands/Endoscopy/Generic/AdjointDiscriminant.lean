import Langlands.Endoscopy.Weighted.JordanDeterminant
import Langlands.LocalField.ResidueNormalization
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Twisted adjoint determinant in exponential coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open NormedSpace Weighted LocalField
open scoped _root_.Topology
universe f a v w

/-- On a square dilation the twisted adjoint discriminant has a moving
factor and the homogeneous discriminant of the undilated commutator. -/
def AdjointDiscriminantStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {L : Type a} [NormedRing L] [NormedAlgebra F L] [CompleteSpace L] [FiniteDimensional F L]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace F W] [FiniteDimensional F W]
    (e : (W × V) ≃ₗ[F] L) (S : L →ₗ[F] L) (θ : MulAut Lˣ) (d : V → V →ₗ[F] V),
    (∀ a b, S (a * b) = S b * S a) → (∀ g : Lˣ, S g.val = ((θ g)⁻¹).val) →
    (∀ u, S (e u) = -e (-u.1,u.2)) →
    (∀ x z, e (0,d x z) = e (0,x) * e (0,z) - e (0,z) * e (0,x)) →
    ∃ U ∈ 𝓝 (0 : V), ∀ (x : V) (t : Fˣ), t ^ 2 • x ∈ U →
      ∀ y p : Lˣ, let g := p⁻¹ * y * θ p
                  θ g = g → g.val = exp (e (0,t ^ 2 • x)) →
                  let D := (1 : Module.End F L) + (LinearMap.mulLeftRight F
                    (y.val,(y⁻¹).val)).comp S
                  let a := residueNormalizedAbsoluteValue F
                  (∀ z, D z = 0 ↔ ∃ u, d x u = 0 ∧ p.val * e (0,u) * (p⁻¹).val = z) ∧
                  a (detModuloKernel D) = a 2 ^ Module.finrank F W *
                    (a t.val ^ 2) ^ Module.finrank F (V ⧸ (d x).ker) * a (detModuloKernel (d x))

end Langlands.Endoscopy.Generic
