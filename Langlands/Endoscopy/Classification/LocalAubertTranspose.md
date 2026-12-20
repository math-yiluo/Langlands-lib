# Matching tests and virtual traces for Aubert duality

The proof of AGIKMS, Theorem 5.4.1, applies compatibility of transfer with Aubert duality to the tempered identities. This module formulates sufficient conditions on the individual trace evaluations. They are additional analytic inputs. The paper uses compatibility on distributions, and no equivalence of that formulation with these conditions is asserted here.

## Finite combinations

`MatchingSum` stores a list indexed by $\operatorname{Fin}(n)$, with one complex coefficient per entry and the required matching property at each entry. Its `eval` forms the corresponding sum of values. The length, tests and coefficients can depend on the given target tests. They are common to all the old labels in the comparison.

For an Aubert row, `oldTrace` evaluates the original irreducible character in the original group. `virtualTrace` evaluates the prescribed virtual distribution on the label transported to the target group. The trace uses the Haar measure of the corresponding `LocalGroup`. Connected tests have support on the identity subgroup and are evaluated as full tests by zero extension. `Side.atKey` changes the group index of such a test using the parameter equality of the factor and an equality of keys. This change of index introduces no scalar.

## Principal comparison

`PrincipalTranspose` is a condition for every pair of matching twisted and connected tests. There must be a finite combination of matching pairs for the original principal embedding that simultaneously gives

* the proposed twisted virtual value by evaluation of the original twisted extension and
* each connected virtual trace by evaluation of the corresponding original character.

The original twisted extension and its measure are the ones in `Transfers.gl`. The comparison of the proposed virtual value with the target twisted extension is separate.

## Endoscopic comparison

`Alignment` identifies the original representative in the component quotient, matches the two ordered factor keys with the exchanged sources and preserves each twisting character. `EndoscopicTranspose` requires such a choice for each representative. It then compares a supported full test and its matching pair of connected tests with a single finite combination of old matching triples. Each old full test satisfies `Spectrum.Support` at the original representative, including the outer component when required. The equalities give the virtual trace at every ambient occurrence and the product of the two connected virtual traces at every pair of factor occurrences. On the old side of the latter equality, each summand is itself a product. This permits a sum of pure tensors.

Neither comparison uses the pairing coefficients in its trace equalities. The inverse indices in `AubertRow.sum` are applied when assembling the distributions.
