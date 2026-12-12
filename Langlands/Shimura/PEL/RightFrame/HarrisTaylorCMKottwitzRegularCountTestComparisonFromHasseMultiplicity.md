# Regular count comparison from stable Hasse multiplicity

`CMHarrisKottwitzRegularCountTestComparisonFromHasseMultiplicityStatement`
assumes equality of the relative Hasse multiplicities of geometrically
conjugate regular rational entries for a division algebra. It concludes the
regular count comparison at the conjugated reflex embedding, including
finiteness of the support and equality with the regular Lefschetz geometric
side.

The proof uses the division hypothesis of the comparison to construct the
local models by `regularFibreInnerFormModels_of_division`. These models arise
from the base change of the regular rational centralizer torus. Applying
`regularCountTestComparisonFromInputs` with the resulting models and the
assumed multiplicity constancy gives the comparison.

The implication specializes the regular regrouping in Kottwitz, *Points on
some Shimura varieties over finite fields*, Journal of the American
Mathematical Society **5** (1992), equations (19.2)–(19.5), using the
centralizers of the ordinary and twisted orbital terms of Kottwitz, *On the
λ-adic representations associated to some simple Shimura varieties*,
Inventiones Mathematicae **108** (1992), equations (5.1)–(5.2).
