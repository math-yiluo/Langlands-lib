import Langlands.Representation.Aubert.General.RationalSharpClassFormulaInputs
import Langlands.Representation.Aubert.General.RationalCorrectedGradedVanishingProof
import Langlands.Representation.Aubert.General.RationalSupportCategoryInductionJacquetProof
import Langlands.Representation.Aubert.General.RationalSupportCategoryExactnessDetection
import Langlands.Representation.Aubert.General.RationalCuspidalSupportAssociationProof

/-!
# The signed class formula on the actual rational-point families: proof

Aubert (1995), Corollaire 3.9 (a), extended to finite-length members of
`Alg({I})` as in the 1996 erratum, on the actual standard rational-point
families of every connected reductive group over a nonarchimedean local field:
for every proof `hfl` that, for each standard `J`, normalized induction and
normalized Jacquet restriction along `J` preserve finite length and send short
exact sequences of finite-length representations to short exact sequences
(the proofs from which the maps on exact `K_0` and the unadjusted operator
`D_G` are built), every standard `I` and every finite-length smooth `E`
in `Alg({I})` whose terminal cokernel `E#` has finite length,
`D_G([E]) = (-1)^{|I|} [E#]` in the finite-length Grothendieck group.

The proof applies the conditional assembly
`rationalSharpClassFormula_of_association` to four proved theorems: corrected
graded vanishing (Aubert's erratum, pp. 4688–4689, with the Ban–Jantzen
correction), stability of the support categories under `i_K ∘ r_K` (Renard
VI.7.2–VI.7.3), exactness detection on the support categories (Aubert's
erratum, p. 4687) and association of cuspidal supports (Renard VI.5.4).
-/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- **The signed class formula on the actual rational-point families** (Aubert
1995, Corollaire 3.9 (a), extended to `Alg({I})` by the 1996 erratum). Under
the displayed premises of `RationalSharpClassFormulaStatement`, for every
linear order on the simple roots, every proof `hfl` that, for each standard
`J`, normalized induction and normalized Jacquet restriction along `J` preserve
finite length and send short exact sequences of finite-length representations
to short exact sequences (from which the maps on exact `K_0` and `D_G` are
built), every standard `I` and every finite-length
smooth `E` in the actual support category of `L_I` whose actual terminal
cokernel `E#` has finite length, `D_G([E]) = (-1)^{|I|} [E#]`. The field
universe `u` and the carrier parameter `v` are independent. -/
theorem rationalSharpClassFormula :
    RationalSharpClassFormulaStatement.{u, v} :=
  rationalSharpClassFormula_of_association.{u, v}
    rationalCorrectedGradedVanishing.{u, v}
    rationalSupportCategoryInductionJacquet.{u, v}
    rationalSupportCategoryExactnessDetection.{u, v}
    rationalCuspidalSupportAssociation.{u, v}

end Langlands.Aubert.General.RationalPointFamily
