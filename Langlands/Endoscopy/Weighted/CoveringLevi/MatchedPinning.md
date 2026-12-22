# The base scalar for matched pinnings on a covering Levi

The declarations in `CoveringLevi` use [the root comparison for a covering Levi](../DiagramLeviRoots.md).

Waldspurger, *Le lemme fondamental pondéré tordu*, §5.4, pp. 154–155,
compares a group factor with a Lie factor for a fixed twist. The following
organization of the calculation uses `DiagramRelative` and `DiagramIntegral`.
It retains the type 3 normalization discussed in §2 of the errata.

`MatchedRoots` groups the torus match, the folding, the [root comparison for the
covering Levi](../DiagramLeviRoots.md), and the transfer roots at the base point. It requires residue
characteristic greater than two, a prime-to-residue-characteristic order
bound for the semisimple point, stability of the restrictions under Galois
action, tame root characters, and triviality of the asymmetric characters
on nonzero arguments. `MatchedPinning` equips the resulting Lie orbit with
its splitting, character, embedding into the pinned torus, conjugation data,
dual element and pairing. It requires regularity of the first coordinate
of the relative cocycle.

Assume that the character pulled back by the embedding is the Lie orbit
character. With $t$ the group pinning and $p$ the Lie splitting,
`multiplier_eq` applies `DiagramTransferRoots.leviLieOrbit_scalar` to give

$$
 m = \mathrm{leading}(\epsilon)\,\mathrm{typeThreeCorrection}\,
     \langle t_{\rm rel}(p^{-1}),Z\rangle^{-1}
     \lambda_1(\delta)^{-1}\lambda_Z(\gamma_0).
$$

Here $m$ denotes the complex value of `multiplier`. The first three factors
form `relative`. Membership of the two base points in the chosen cosets
removes the extension values by `multiplier_of_mem`.

`relative_one` is a sufficient criterion. In `FrobeniusTest` the characters
are trivial on units, the two families of root data are units, and the
folding period is prime to the residue characteristic. The pinning factors
through an inertia-fixed element and the embedded Lie splitting. The
inertia product identity, local constancy and integral coordinates at a
lift of Frobenius allow `difference_integral` to give integrality of the
relative cocycle. `relativeConstant_one` uses this, the integral model,
point reciprocity with its valuation conditions, and unramifiedness of the
dual cocycle to finish. Tameness alone does not supply the condition on
units. The multiplier formula remains available without this criterion.
