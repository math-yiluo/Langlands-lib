import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalTransferRelations
import Langlands.Global.AdeleQuotientCompactProof

/-! # Global transfer from `GL_{r+1}` to a central division algebra with two division places -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Automorphic Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura.FiniteUnitary
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel

set_option maxRecDepth 2048 in
/-- **Transfer from `GL_{r+1}`.** Let `A` be a central division algebra of dimension
`(r + 1)²` over a number field `F`, division at the distinct finite places `v₀`, `v₁` and
split at every other place. Every cuspidal realization `S` of `GL_{r+1}` over `F` with
unitary central character `χ`, a band unitary form `b`, and a presentation `P` of the
source class (trivial on the positive split centre, irreducible admissible components,
supercuspidal at `v₀`, square-integrable at `v₁`) has a closed irreducible summand `T` of
the canonical quotient `L²` of the unit group of `A` in the global transfer relation with
`P`. -/
def DivisionAlgebraSupercuspidalGlobalTransferStatement : Prop :=
  ∀ (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    (r : ℕ), Algebra.IsCentral F A → (∀ a : A, a ≠ 0 → IsUnit a) →
    Module.finrank F A = (r + 1) ^ 2 →
    ∀ v₀ v₁ : Langlands.Global.FinitePlace F, IsTwoPlaceDivisionDatum A r v₀ v₁ →
    letI : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
    ∀ (hCST : CentralSplitTorusCharacterStatement.{0})
      (hG : IsConnectedReductive (divisionGroup (E := F) (A := A)))
      (S : CuspidalOperatorRealization F r) (P : CuspidalSpectralPresentation.{0, 0} S)
      (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
      (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
      (hb : OperatorDeterminantSlice.ComputesBandInnerProduct S.realization b),
      IsSupercuspidalTransferSource P v₀ v₁ →
      ∃ T : Subrepresentation
          (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG),
        IsClosedIrreducible T ∧
          IsDivisionAlgebraGlobalTransfer A P v₀ v₁ χ hχ hSχ b hb hCST hG T

end Langlands.Shimura.HarrisClozel
