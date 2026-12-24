# Proper spectral contributions and the packet projection

The component comparison in Arthur, *The Endoscopic Classification of
Representations*, pp. 189–191 and 197–201, (4.3.9), (4.4.11) and
(4.5.2)–(4.5.8), motivates this sufficient criterion for the ordinary
Hecke comparison at a non-elliptic parameter. See also Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
pp. 121 and 129–130, (5.5.19)–(5.5.20), (5.6.32) and (5.7.2).

`ProperExpansions` takes as input two expansions at a common symmetric
test representing the given level test. The proper spectral contribution
is a signed sum of regular Weyl terms. The full weighted endoscopic
expression on the associated endoscopic tests is a signed sum over
elliptic representatives. Both sums use the same real normalization and
component signs. The change of variable by $s_\psi$ is implicit in the
indexing of the endoscopic terms and explicit in `Descends`.

`BalancedFactors` asks that the operator forms at $x$, at a distinguished
finite place and away from it, be scalar multiples of the corresponding
endoscopic forms at $s_\psi x$, with scalars of product one. The lemma
`BalancedFactors.eq` cancels these scalars on product tests and invokes
uniqueness in the finite-place product theorem to identify the forms on
all symmetric tests. No nonvanishing hypothesis on their values is needed.

`ProperExpansions.cancel` applies `Single` with the descent identities
on each fibre. The coefficient identity from `SigmaStatement` on the
barred group then identifies the two weights. Equality of the forms gives
equality of the summands with their common sign. Consequently the full
weighted endoscopic expression equals the proper spectral contribution.

`WeightedProducts.of_proper` assumes the occurrence model has empty copy
type. Its projected packet trace therefore vanishes. Given matching tests
and separated local values with these expansions, the equality just proved
gives `WeightedProducts` with the proper contribution retained. This is a
conditional result. It does not construct the grouped expansions or deduce
factor proportionality, descent or emptiness from the parameter.
