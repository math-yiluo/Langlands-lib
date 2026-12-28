import Langlands.Endoscopy.Weighted.JordanDeterminant
import Langlands.LocalField.ResidueNormalization
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Absolute discriminants near an involution -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open NormedSpace Weighted LocalField Filter
open scoped _root_.Topology
universe f v w

/-- On the fixed block the exponential preserves the absolute discriminant.
The moving block of an involution contributes a power of the modulus of two. -/
def ExponentialDiscriminantStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace F W] [FiniteDimensional F W],
    ∃ U ∈ 𝓝 (0 : V →L[F] V), ∃ P ∈ 𝓝 (1 : W →L[F] W),
      ∀ A ∈ U, let D := (1 - exp A).toLinearMap
               let a := residueNormalizedAbsoluteValue F
               D.ker = A.toLinearMap.ker ∧ a (detModuloKernel D) = a (detModuloKernel A.toLinearMap) ∧
               ∀ B ∈ P, let M := (1 + B).toLinearMap
                        Function.Injective M ∧
                        a (detModuloKernel (D.prodMap M)) =
                          a (detModuloKernel A.toLinearMap) * a 2 ^ Module.finrank F W

end Langlands.Endoscopy.Generic
