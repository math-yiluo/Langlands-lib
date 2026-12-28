import Langlands.Endoscopy.LieKernel.SplitMatrixTest

/-! # Evaluation of the normalized Fourier kernel on split regular pairs -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- The regularity, Weyl order, half-discriminant and kernel evaluation in
`SplitMatrixTestStatement`, independently of its existence assertion. -/
def SplitMatrixEvaluationStatement : Prop :=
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
    ∀ a b : F, a ≠ b →
      Regular G (diag a b) ∧ weylOrder G (diag a b) = 2 ∧
      lieDiscriminantFactor F (diag a b) = LocalField.residueNormalizedAbsoluteValue F (a - b) ∧
      ∀ P : Kernel G ψ, P.IsKernel → tracePair P → ∀ c d : F, c ≠ d →
        P.iHat (diag a b) (diag c d) =
          ψ.complex (a * c + b * d) + ψ.complex (a * d + b * c)

end Langlands.Endoscopy.LieKernel
