import Langlands.Shimura.PEL.HarrisKottwitzBinaryPosition

/-! # Matrix and lattice bounds from the shifted Harris test -/

open NumberField Langlands.Global.AdelicFunctoriality

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple
open KottwitzLocal KottwitzUnramified KottwitzDual
open scoped KottwitzLocal TensorProduct

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

/-- A shift in the Hodge double coset bounds both points, prescribes the
binary counts at the shift and controls virtual Frobenius on the original
reference lattice. -/
def ShiftedTestStatement : Prop :=
  ∀ {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j) (δ : T.ExtensionPoints) (s : ℕ)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat), c.level = Kp.level.subgroup →
    (∃ k l : T.extensionSubgroup, (T.twist)^[s] δ = k.val * T.representative * l.val) →
    MatrixBounds T.geometric T.extension δ ∧
    MatrixBounds T.geometric T.extension ((T.twist)^[s] δ) ∧
    (∃ P : BinaryPosition T ((T.twist)^[s] δ), ∀ i, P.count i = C.hodgeFunction i) ∧
    ∀ x : T.extension.field.Carrier ⊗[ℚ] A, x ∈ periodReference T.extension Dat →
      (p : T.extension.field.Carrier) • virtualPhi T.extension δ x ∈ periodReference T.extension Dat ∧
      ∃ y ∈ periodReference T.extension Dat, virtualPhi T.extension δ y = x

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
