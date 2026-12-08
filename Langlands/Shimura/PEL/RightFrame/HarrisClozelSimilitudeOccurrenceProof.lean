import Langlands.Shimura.PEL.HarrisTaylorCMClozelRationalCoefficientProof
import Langlands.Shimura.PEL.RightFrame.ClozelRationalTensorOccurrence
import Langlands.Shimura.Unitary.ClosedIrreducibleArchimedeanConstituentProof
import Langlands.Shimura.Unitary.SimilitudeCohomologicalRationalityProof

/-! # Rational cohomological similitude occurrence -/

noncomputable section

open NumberField _root_.Algebra

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

set_option maxHeartbeats 1300000 in
/-- **Rational cohomological similitude occurrence attached to a unitary summand** (Clozel 1991,
Lemma 5.6, (5.18) and §5.3; Clozel 1990, Proposition 3.16). This proves
`ClozelSimilitudeOccurrenceStatement D C`; see the paired page of the statement module for the
full setup. Let the datum `D` with Harris charts `C` be a division datum, and suppose `3 ≤ r + 1`
or there is a real place other than `C.distinguished`. Let `T₀` be a closed irreducible summand
of the unitary `L²` space, and let `wt` be a regular weight. Suppose that, for every Clozel
coefficient system of weight `wt`, `T₀` contains an irreducible archimedean `(𝔤, K₀,∞)`-module
with nonzero cohomology. Then there is a similitude finite part `π_f` over a number field. It is
admissible, irreducible after base change to `ℂ`, and cohomological in degree `r` for an
absolutely irreducible coefficient of regular highest weight. Its CM scalars act through an
algebraic Hecke character, and each specified local factor maps nontrivially into `T₀`. -/
theorem clozelSimilitudeOccurrence :
    ClozelSimilitudeOccurrenceStatement D C :=
  clozelSimilitudeOccurrence_of_coefficient_uniqueness_rationality D C
    (clozelRationalCoefficient D C) (D.closedIrreducibleArchimedeanConstituentUniqueness C)
    (D.similitudeCohomologicalRationality C)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
