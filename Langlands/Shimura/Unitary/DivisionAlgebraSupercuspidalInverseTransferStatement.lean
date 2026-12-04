import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalTransferRelations
import Langlands.Global.AdeleQuotientCompactProof

/-! # Every summand of the supercuspidal division class comes from `GL_{r+1}` -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Automorphic Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura.FiniteUnitary
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel

set_option maxRecDepth 2048 in
/-- **Transfer to `GL_{r+1}`.** In the setting of
`DivisionAlgebraSupercuspidalGlobalTransferStatement`, every closed irreducible summand `T`
of the canonical quotient `L²` of the unit group of `A` whose component at `v₀` is the local
Jacquet–Langlands partner of a supercuspidal representation is in the global transfer relation
with a presentation of the source class of a cuspidal realization of `GL_{r+1}` with unitary
central character and a band unitary form. -/
def DivisionAlgebraSupercuspidalInverseTransferStatement : Prop :=
  ∀ (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    (r : ℕ), Algebra.IsCentral F A → (∀ a : A, a ≠ 0 → IsUnit a) →
    Module.finrank F A = (r + 1) ^ 2 →
    ∀ v₀ v₁ : Langlands.Global.FinitePlace F, IsTwoPlaceDivisionDatum A r v₀ v₁ →
    letI : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
    ∀ (hCST : CentralSplitTorusCharacterStatement.{0})
      (hG : IsConnectedReductive (divisionGroup (E := F) (A := A)))
      (T : Subrepresentation
        (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG)),
      IsClosedIrreducible T → IsSupercuspidalDivisionSummand A r v₀ T →
      ∃ (S : CuspidalOperatorRealization F r) (P : CuspidalSpectralPresentation.{0, 0} S)
        (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
        (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
        (hb : OperatorDeterminantSlice.ComputesBandInnerProduct S.realization b),
        IsSupercuspidalTransferSource P v₀ v₁ ∧
          IsDivisionAlgebraGlobalTransfer A P v₀ v₁ χ hχ hSχ b hb hCST hG T

end Langlands.Shimura.HarrisClozel
