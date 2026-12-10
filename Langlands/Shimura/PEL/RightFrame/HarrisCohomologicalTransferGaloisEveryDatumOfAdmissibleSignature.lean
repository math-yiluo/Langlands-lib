import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferGaloisStatement
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferIndexGaloisReductionStatement

/-! # The Galois statement on every datum from the admissible-signature data

`HarrisCohomologicalTransferGaloisStatement D C` assumes the rank or signature alternative
`3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished` among its own hypotheses. So the restricted form
`HarrisCohomologicalTransferGaloisEveryAdmissibleSignatureDatumStatement`, which asks for the
Galois statement only on the data satisfying that alternative, already implies the Galois
statement on every datum, `HarrisCohomologicalTransferGaloisEveryDatumStatement`. -/

universe uV

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

/-- **The Galois statement on every datum from the data with the rank or signature
alternative.** `HarrisCohomologicalTransferGaloisEveryAdmissibleSignatureDatumStatement`
implies `HarrisCohomologicalTransferGaloisEveryDatumStatement`, both with the Galois
representations in universe `uV`. The per-datum statement
`HarrisCohomologicalTransferGaloisStatement` (Clozel 1991, the proof of Théorème 5.3 and
§5.3, printed pp. 141–144, with Kottwitz 1992, Theorem 1 and §6) assumes the alternative
`3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished` itself, so restricting it to the data satisfying
the alternative loses nothing. -/
def HarrisCohomologicalTransferGaloisEveryDatumOfAdmissibleSignatureStatement : Prop :=
  HarrisCohomologicalTransferGaloisEveryAdmissibleSignatureDatumStatement.{uV} →
    HarrisCohomologicalTransferGaloisEveryDatumStatement.{uV}

/-- The Galois statement on every datum follows from the restricted form: at a datum,
introduce the hypotheses of `HarrisCohomologicalTransferGaloisStatement`, give its rank or
signature alternative to the restricted form, and apply the result to the same
hypotheses. -/
theorem harrisCohomologicalTransferGaloisEveryDatum_of_admissibleSignature :
    HarrisCohomologicalTransferGaloisEveryDatumOfAdmissibleSignatureStatement.{uV} := by
  intro h E F A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r D L _ _ _ _ _ τ₀ C _ _ hDiv hAlt
  exact h D C hAlt hDiv hAlt

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
