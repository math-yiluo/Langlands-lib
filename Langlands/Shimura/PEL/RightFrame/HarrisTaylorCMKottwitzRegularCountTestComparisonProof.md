# The regular count comparison on the Harris CM tower

`regularCountTestComparison` proves `CMHarrisKottwitzRegularCountTestComparisonStatement`.
It gives finite support of the regular triple summands and identifies their
Hasse-kernel-weighted sum with the equally weighted Lefschetz geometric side.

The proof obtains the CM-field instance for \(K\) from its totally complex
quadratic extension of the totally real field \(E\) via `IsCMField.ofCMExtension`.
It uses the division hypothesis of the statement twice.
`relativeHasseMultiplicity_eq_of_geometricConjugacy` identifies the relative
Hasse multiplicities of two regular rational points in the same stable class.
`regularFibreInnerFormModels_of_division` uses the base change of the regular
rational centralizer torus as the common model for ordinary and twisted
centralizers throughout the matching fibre at the conjugated reflex embedding.

These are the two premises of `regularCountTestComparisonFromInputs`. That
theorem regroups the rational geometric terms by stable and ordinary adelic
classes, using the relative Hasse multiplicity and the compact real centralizer
mass. It compares the away orbital integrals through the Hecke labels and uses
the local matching identity to compare the grouped twisted orbital integrals
with the stable orbital integral at \(p\). The regular support hypotheses
give the restriction on the rational geometric terms.

The regrouping and orbital comparisons follow Kottwitz, *Points on some
Shimura varieties over finite fields*, J. Amer. Math. Soc. **5** (1992),
equations (19.2)–(19.5), pp. 441–442, and *On the λ-adic representations
associated to some simple Shimura varieties*, Invent. Math. **108** (1992),
Lemmas 3.1 and 4.1 and equations (5.1)–(5.2), pp. 658–663.
