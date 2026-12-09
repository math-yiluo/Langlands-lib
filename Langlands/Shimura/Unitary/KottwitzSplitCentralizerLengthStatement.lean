import Langlands.Shimura.Unitary.KottwitzSplitTwistedCentralizerChart
import Langlands.GroupScheme.SemisimpleUnitsSplitRankStatement
import Mathlib.RingTheory.Length

/-! # Split ranks of centralizer models at the split charts as lengths -/

noncomputable section

open NumberField

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.Global TraceFormula

local instance padicFieldCharZeroL {p : ℕ} [Fact p.Prime] (F : PadicField.{uU} p) :
    CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- **Split ranks of centralizer models as lengths.** Assume the split rank formula for unit
groups of semisimple algebras (`SemisimpleUnitsSplitRankStatement`, in the two universes
needed). Let `p` be a prime at which every place of `E` above `p` splits in `K`, `c` an
unramified chart at `p`, `D` a test datum, `γ ∈ G(ℚ_p)` semisimple, `x` stably conjugate to
`γ` and `δ ∈ G(L)` with ordered norm associated with `γ`. Then for every connected reductive
model `IF` of the centralizer of `x` and every model `IU` of the Frobenius twisted centralizer
of `δ` (`CentralizerModel`), the split ranks are the lengths of the centralizer algebra `C_x`
(`chartCentralizerAlgebra`) and of the twisted centralizer algebra `C'_δ`
(`twistedChartCentralizerAlgebra`) as modules over themselves. -/
def SplitChartCentralizerLengthStatement : Prop :=
  GroupScheme.SemisimpleUnitsSplitRankStatement.{0, v} →
  GroupScheme.SemisimpleUnitsSplitRankStatement.{0, max v uU} →
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime]
    (h : IsSplitAbovePrime E K p)
    (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
    (nfun : (K →+* ℂ) → ℕ) (j : ℕ) (D : TestDatum.{u, v, w, uU} c θ nfun j)
    (gamma : LocalPoints σ (rationalPrimePlace p)), IsSemisimple D.geometric gamma →
    ∀ (x : LocalPoints σ (rationalPrimePlace p)) (δ : D.ExtensionPoints),
      IsStablyConjugate gamma x → D.IsNormOf gamma δ →
      letI := D.extensionAlgebra
      letI := D.extensionScalarTower
      ∀ (IF : CentralizerModel (p := p) (AlgHom.id (BaseField p) (BaseField p)) x)
        (IU : CentralizerModel (p := p) D.extensionFrobenius δ),
        GroupScheme.splitRank IF.group =
            Module.length (chartCentralizerAlgebra c h x) (chartCentralizerAlgebra c h x) ∧
          GroupScheme.splitRank IU.group =
            Module.length (twistedChartCentralizerAlgebra D h δ)
              (twistedChartCentralizerAlgebra D h δ)

end Langlands.Shimura.KottwitzLocal
