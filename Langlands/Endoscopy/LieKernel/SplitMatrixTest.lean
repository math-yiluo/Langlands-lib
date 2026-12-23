import Langlands.Endoscopy.LieKernel.Analysis
import Langlands.GroupScheme.Lie.GeneralLinearAdjoint
import Langlands.GroupScheme.Reductive.GeneralLinear

/-! # Split regular pairs in the Lie algebra of GL₂ -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- For the trace pairing and split regular arguments, the normalized kernel
is the sum of the two Weyl translates of the diagonal bicharacter. -/
def SplitMatrixTestStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (ψ : UnitaryAdditiveCharacter F),
    let G := GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
    letI : Smooth G.X.hom := (isConnectedReductive_generalLinear F (Fin 2)).smooth
    let m : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] Space G :=
      GeneralLinear.DualNumber.pointKernelLinearEquiv (R := CommRingCat.of F) (A := F)
    let diag := fun a b : F => m (Matrix.diagonal ![a, b])
    let tracePair := fun P : Kernel G ψ =>
      ∀ X Y, P.pairing.form (m X) (m Y) = Matrix.trace (X * Y)
    (∀ dg : Ambient G, ∃ P : Kernel G ψ, P.dg = dg ∧ P.IsKernel ∧ tracePair P) ∧
    ∀ a b : F, a ≠ b →
      Regular G (diag a b) ∧ weylOrder G (diag a b) = 2 ∧
      lieDiscriminantFactor F (diag a b) = LocalField.residueNormalizedAbsoluteValue F (a - b) ∧
      ∀ P : Kernel G ψ, P.IsKernel → tracePair P → ∀ c d : F, c ≠ d →
        P.iHat (diag a b) (diag c d) =
          ψ.complex (a * c + b * d) + ψ.complex (a * d + b * c)

end Langlands.Endoscopy.LieKernel
