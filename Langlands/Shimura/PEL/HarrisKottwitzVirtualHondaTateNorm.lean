import Langlands.Shimura.PEL.HarrisKottwitzSimilitudeField
import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualOccurrence

/-! # Norm in the regular field at the characteristic prime -/

open NumberField Langlands.Global
open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

/-- The matching norm witness for a regular element in the division case
already gives a cyclic norm in the maximal subfield at `p`. -/
def VirtualRegularFieldNormStatement
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (t : KottwitzTriple D p U.field.Carrier) : Prop :=
  let σ := U.frobenius.restrictScalars ℚ
  let M := D.similitudeSubfield t.rational
  let g : M := ⟨(D.rationalInvolution.underlyingUnit t.rational : A),
    Algebra.self_mem_adjoin_singleton _ _⟩
  D.IsDivision → IsRegularRational D t.rational →
  t.HasMatchingNorm σ r (U.embedding.restrictScalars ℚ) →
    ∃ b : U.field.Carrier ⊗[ℚ] M,
      ((List.range r).map fun i => AlgebraInvolution.changeCoefficients (σ ^ i).toAlgHom b).prod =
        (1 : U.field.Carrier) ⊗ₜ[ℚ] g

end Langlands.Shimura.PEL.KottwitzPointCount
