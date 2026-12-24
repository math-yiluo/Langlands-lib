# Transfer at the full Levi pair for all centralizer measures

This module states the field comparison used for the nonstandard
fundamental lemma for Lie algebras of Waldspurger, *L'endoscopie tordue
n'est pas si tordue*, §4.10 (p. 52), in the form needed for hypothesis (f)
of the theorem in §4.11 (p. 52). The comparison is formulated in the language
of the weighted Lie families of [PairedLocal](../Weighted/PairedLocal.md),
specialized to the full Levi pair, where the weighted identity of
Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Theorem 17.9 (p. 174), becomes an unweighted identity.

The namespace `Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures` contains
`LaurentPairedInput` and `FullLeviTransferStatement` for this formulation.
The [comparison with the original measures](FullLeviTransferByDiagram.md)
uses the measures supplied by the two witnesses. Here the same witnesses
must satisfy the identity for every choice of centralizer measures.
The conclusion `FullLeviIdentity` comes from [FullLeviTransfer](FullLeviTransfer.md).
That module also states the comparison assuming the Laurent identity for all
families. The [proof of that comparison](FullLeviTransferProof.md) uses the
universal Laurent hypothesis. Here the Laurent hypothesis prescribes only the
induced diagrams and the field comparison requires the order of the common
acting group to be prime to the residue characteristic.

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

`LaurentPairedInput M k` is an existence statement over the Laurent series
field $k((t))$. Take an unramified quotient of the Galois group of $k((t))$
onto $\Gamma$, a real frame $e$, induced diagrams $A_1, A_2$ of the trivial
root inductions of the two Levi data (`InducedDiagram (RootInduction.trivial
M.levi₁)` and its analogue for `M.levi₂`), and a prime $p$ equal to the
characteristic. Suppose that $p$ is good for the action (`ρ.GoodAt p`), that
$p$ does not divide the order of $\Gamma$, and that the first frame is
invariant (`InvariantFrame ρ.first e`). Then there are unramified stable Lie
families $X, Y$ over $k((t))$ with `X.A = A₁` and `Y.A = A₂` such that
`PairedLocalIdentity M (X.withMeasures mx) (Y.withMeasures ny) p` holds for
all measure systems `mx : X.MeasureSystem` and `ny : Y.MeasureSystem`
(`StableLieFamily.withMeasures` of
[PairedLocalMeasures](../Weighted/PairedLocalMeasures.md) keeps the
geometric data of a family and replaces its centralizer measures). Taking
the families' own measures gives `PairedLocalIdentity M X Y p`.

Only the induced diagrams of $X$ and $Y$ are prescribed. The groups and
integral models of the families are not. The centralizer measures are
arbitrary: since `PairedAt` asks the measures used at the two parameters to
be paired (`PairedHaar`), the identity concerns exactly the parameters at
which the chosen measures are paired. This is the form the field comparison
uses. `RankUniformTransferStatement` compares families over the two fields
that have the same diagrams and are otherwise arbitrary, and pairs them only
after replacing their centralizer measures by measure systems that it
chooses, with `PairedRescaling` relating the stable values before and after
the replacement. Ngô's `MatchedLieIntegrals` is likewise stated
for all matching Haar measures.
The identity of Halleck-Dubé's Theorem 17.9 holds for all unramified families.
The existence form is what an equal-characteristic identity for particular
groups gives directly, for instance one for unramified groups built as twists
of split groups by unramified torsors. The extra condition that $p$ does not
divide the order of $\Gamma$ is the one under which `LocalModelStatement` of
[LocalModel](../Weighted/LocalModel.md) gives integral quasi-split local
models. The Laurent series field carries the valuation
`LocalField.Laurent.valuativeRel`, as in `PairedLaurentInput` of
[LaurentInputs](../Weighted/LaurentInputs.md). Unlike `PairedLaurentInput`,
the hypothesis concerns only the given Levi pair of the given isogeny and
action.

## The field comparison

`FullLeviTransferStatement` asserts the following. Let $N$ be a rank bound,
$k$ a finite field with as many elements as the residue field of $F$, and
write $p$ for the characteristic of $k$. Suppose that both character lattices
have rank at most $N$, that $2 < p$, that `WaldspurgerGood N p` holds, and
that the lattices of $\psi$ agree over $\mathbb Z_p$
(`Isogeny.LatticeCompatible`), and that $p$ does not divide the order of
$\Gamma$. Assume `WeightedFacetIndependenceStatement`,
the single-orbit comparison of Waldspurger, *Endoscopie et changement de
caractéristique : intégrales orbitales pondérées*, §7.3 (p. 1812), at the
hyperspecial facet, and the Laurent identity `LaurentPairedInput M k`. Then
`FullLeviIdentity M U W` holds over $F$ for every pair of unramified families
$U, W$ whose first frame is invariant under the Weyl group and the action
(`InvariantFrame ρ.first e`).

The field $F$ is arbitrary. In the application it has characteristic zero.
The bound on $p$ depends only on $N$ through `WaldspurgerGood`, as in
`RankUniformTransferStatement` of
[RankUniformTransfer](../Weighted/RankUniformTransfer.md), which the Library
proves as `rankUniformTransfer`. The lattice condition at $p$ and the
condition on the order of $\Gamma$ remain separate hypotheses.
The hypotheses impose no condition on the ramification
of $F$ over $\mathbb Q_p$.

In Waldspurger's simultaneous comparison the two
fields have the same residue field, the regular parameters of the two
fields correspond through the same tame labels on both members of the pair
at once (`PairedMatching`), the stable values at corresponding parameters
agree after the common rescaling of the centralizer measures
(`PairedRescaling`), and both stable values vanish away from the integral
parameters. The Laurent identity, for families over $k((t))$ with the same
induced diagrams as $U$ and $W$, then transfers to $F$. The module states
this comparison and does not prove it.
