# Character coefficients from covered isotypic subspaces

`kpIsotypicCharacter` associates a distribution on a locally compact Hausdorff
totally disconnected group to a subspace of the adelic quotient $L^2$, a
homomorphism into the cover, and a Haar measure. When there is an irreducible
admissible representation with carrier in `Type` satisfying
`IsKPL2RightTranslationIsotypic`, choose the distribution character of such a
representation. In the absence of a witness the definition gives zero.

This assignment is internal to the character prescription in
`KPInvariantSpectralExpansionStatement`. In particular, it can be evaluated
on different spaces of local models without making a common choice for all
subspaces. `kpIsotypicCharacter_eq` uses
`IsKPL2RightTranslationIsotypic.nonempty_equiv` and invariance of the
finite-rank distribution trace under equivalence to show that **every**
qualifying model gives the chosen character. When a closed subspace has a
model, `IsKPL2UnitarilyEquivalent.isotypic` transports it across a unitary
identification, so the two characters agree. Nonvanishing of the distribution
excludes the zero extension and gives existence of a model.

## Finite product at fixed norm

`kpCoveredCoefficient` takes a finite family of these local maps and tests,
a set $B$ of subspaces, a coefficient character, norm labels $d$, a norm
$t$, and a scalar function $a$ for the archimedean traces. On a discrete
member $X$ of $B$ with the required coefficient character and $d(X)=t$,
it multiplies the local distribution values by $a(X)$. Elsewhere it is zero.
`kpCoveredCoefficient_support` follows by splitting the two conditions.
`kpCoveredCoefficient_eq` applies the local identification at each index,
so the prescribed product holds simultaneously for all families of admissible
irreducible isotypic models, including an empty family.

The norm labels and archimedean trace function are inputs. These identities
alone give no convergence assertion about sums over subspaces.
