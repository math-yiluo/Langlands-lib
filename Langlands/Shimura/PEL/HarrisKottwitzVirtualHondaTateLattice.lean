import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualOccurrence

/-! # The integral ordered norm of a virtual lattice -/

open NumberField Langlands.Global
open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

/-- The arithmetic twisted operator has inverse ordered norm at the given
period. The lattice inclusion forces the ordinary ordered norm to be integral. -/
def VirtualLatticeNormStatement
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (t : KottwitzTriple D p U.field.Carrier) : Prop :=
  let N := (t.norm (U.frobenius.restrictScalars ℚ) r).val.1
  (∀ x, (virtualPhi U t.delta)^[r] x * N.val = x) ∧
  (HasVirtualLattice (D := D) U t.delta →
    ∃ q : Polynomial (virtualIntegers U), q.Monic ∧
      q.eval₂ ((algebraMap U.field.Carrier (U.field.Carrier ⊗[ℚ] A)).comp
        (virtualIntegers U).subtype) N.val = 0)

end Langlands.Shimura.PEL.KottwitzPointCount
