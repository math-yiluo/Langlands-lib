# The paired Lie identity at the full Levi pair across local fields

This module states the field comparison used for the nonstandard
fundamental lemma for Lie algebras of Waldspurger, *L'endoscopie tordue
n'est pas si tordue*, §4.10 (p. 52), in the form needed for hypothesis (f)
of the theorem in §4.11 (p. 52). The comparison is formulated in the language
of the weighted Lie families of [PairedLocal](../Weighted/PairedLocal.md),
specialized to the full Levi pair, where the weighted identity of
Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Theorem 17.9 (p. 174), becomes an unweighted identity.

## The identity at the full Levi pair

Fix an isogeny of based root data $\psi : A \to B$, a common action $\rho$
of a finite group $\Gamma$ on both data, and a Levi pair $M$ for $\rho$ with
`M.first = Set.univ` and `M.second = Set.univ`. Over a nonarchimedean local
field $F$ with an unramified quotient $\pi$ of its Galois group onto
$\Gamma$, let $U$ and $W$ be stable Lie families for the two data, with
real frames $e$ and its transport by `realPush ψ`.

`FullLeviIdentity M U W` asserts `U.stable b = W.stable c` for every pair of
regular parameters $b, c$ with `PairedAt M U W b c`. This is the conclusion
of `PairedLocalIdentity` with coefficient one, for all paired parameters and
not only the integral ones. At the full Levi pair `CommonAction.coefficient`
is the quotient of the relative index `ρ.index Set.univ Set.univ` by itself.
This index is positive by `CoefficientPositiveStatement`, so the coefficient
of Theorem 17.9 is one there, and the identity is written with this value.

`LaurentPairedInput M k` is `PairedLocalIdentity M X Y p` for every
unramified quotient of the Galois group of the Laurent series field
$k((t))$ onto $\Gamma$, every pair of families $X, Y$ over $k((t))$ and
every prime $p$ equal to the characteristic. The Laurent series field
carries the valuation `LocalField.Laurent.valuativeRel`, as in
`PairedLaurentInput` of [LaurentInputs](../Weighted/LaurentInputs.md). Unlike
`PairedLaurentInput`, the hypothesis concerns only the given Levi pair of the
given isogeny and action.

## The field comparison

`FullLeviTransferStatement` asserts the following. Let $N$ be a rank bound,
$k$ a finite field with as many elements as the residue field of $F$, and
write $p$ for the characteristic of $k$. Suppose that both character lattices
have rank at most $N$, that $2 < p$, that `WaldspurgerGood N p` holds, and
that the lattices of $\psi$ agree over $\mathbb Z_p$
(`Isogeny.LatticeCompatible`). Assume `WeightedFacetIndependenceStatement`,
the single-orbit comparison of Waldspurger, *Endoscopie et changement de
caractéristique : intégrales orbitales pondérées*, §7.3 (p. 1812), at the
hyperspecial facet, and the Laurent identity `LaurentPairedInput M k`. Then
`FullLeviIdentity M U W` holds over $F$ for every pair of unramified families
$U, W$ whose first frame is invariant under the Weyl group and the action
(`InvariantFrame ρ.first e`).

The field $F$ is arbitrary; in the application it has characteristic zero.
The bound on $p$ depends only on $N$ through `WaldspurgerGood`, as in
`RankUniformTransferStatement` of
[RankUniformTransfer](../Weighted/RankUniformTransfer.md), which the Library
proves as `rankUniformTransfer`; the lattice condition at $p$ remains a
separate hypothesis. The hypotheses impose no condition on the ramification
of $F$ over $\mathbb Q_p$.

The mathematical route is Waldspurger's simultaneous comparison: the two
fields have the same residue field, the regular parameters of the two
fields correspond through the same tame labels on both members of the pair
at once (`PairedMatching`), the stable values at corresponding parameters
agree after the common rescaling of the centralizer measures
(`PairedRescaling`), and both stable values vanish away from the integral
parameters. The Laurent identity then transfers to $F$. The module states
this comparison and does not prove it.
