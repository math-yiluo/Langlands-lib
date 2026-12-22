# From Ngô's equal-characteristic identity to the unit identity in characteristic zero

This module divides the deduction of the nonstandard fundamental lemma for
Lie algebras in characteristic zero, Waldspurger, *L'endoscopie tordue n'est
pas si tordue*, §4.10 (p. 52), from Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Théorème 1.12.7, into separately stated steps. This is the
form of the lemma that hypothesis (f) of the theorem of §4.11 (p. 52) asks for
the triple $(H_{\epsilon,\mathrm{SC}}, \bar H_{\mathrm{SC}}, j_*)$; that triple
satisfies the hypotheses of §1.7 and §4.10 by condition (d) there, so it is an
instance of the statements below. The steps meet in the language of the
stable Lie families of [PairedLocal](../Weighted/PairedLocal.md) at the full
Levi pair. The field comparison between them is
`FullLeviTransferStatement` of [FullLeviTransfer](FullLeviTransfer.md). The
module states the steps and proves none of them.

## The stable sums

`NonstandardUnitSumsStatement` has the hypotheses of
`NonstandardUnitStatement` in [UnitTransfer](UnitTransfer.md): a rank bound
$n$ and an existential bound $N$ chosen before the field, a nonarchimedean
local field $F$ of characteristic zero with residue characteristic
$p > N$, a nonstandard triple `T : Triple A B` with character ranks at most
$n$ and positive scales `T.b i` of $p$-adic valuation zero, reductive integral
models $M_1, M_2$, ambient Haar measures giving `M₁.integralPoints` and
`M₂.integralPoints` mass one, and the indicators of the two hyperspecial Lie
lattices. Its conclusion is `LeviTriple.SumsMatch` of
[TripleSumTransfer](TripleSumTransfer.md): equality of the two stable sums of
unnormalized orbital integrals for all matched measure families at all
corresponding regular pairs. It asserts neither existence of matched
families nor convergence.

`NonstandardUnitAssemblyStatement` asserts that this identity,
`TripleMatchedFamiliesStatement` and `StableFamilyConvergesStatement` give
`NonstandardUnitStatement`. The latter two are the existence of matched
families and the absolute convergence of the orbital integrals, stated in
[TripleSumTransfer](TripleSumTransfer.md) for all triples and all regular
pairs. They are independent of the residue characteristic.

## The realization in characteristic zero

`UnitRealizationStatement` asserts that for every rank bound $n$ there is
$N$ such that, under the hypotheses above, the following hold.

- $2 < p$, `WaldspurgerGood n p`, the lattices of the isogeny `T.j` agree over
  $\mathbb Z_p$, and the residue field is good for `T.j` in the sense of
  Ngô §1.12.5 and of both based root data
  (`GoodResidueCharacteristic`).
- There are a finite group $\Gamma$, a common action $\rho$ of $\Gamma$ on the
  two based root data of `T.j`, the full Levi pair $M$, an unramified
  quotient $\pi$ of the Galois group of $F$ onto $\Gamma$, a real frame $e$ of
  the cocharacters of the first datum invariant under the Weyl group and the
  action, and two unramified stable Lie families $U, W$ over $F$, such that
  `FullLeviIdentity M U W` implies `T.toLeviTriple.SumsMatch dg dh f h`.

The mathematical content is the passage of §§1.7 and 4.10 to the language of
the families. The Galois actions of the two unramified groups factor through
a common finite unramified quotient compatibly with `T.j` (`T.galois`). Since
both groups are simply connected and the scales are $p$-units, the push of
coroots of `T.j` is invertible over $\mathbb Z_{(p)}$, which gives the
lattice condition and Ngô's condition on the indices of the isogeny. The
families are built on the given hyperspecial models, so their ambient
measures are those of `dg` and `dh`. A corresponding regular pair of
`LeviTriple.lieMap` gives a pair of regular parameters, after identifying the
algebraic closure $K$ with the separable closure of $F$. The passage
identifies the stable value of a family at the full Levi pair with the
discriminant-weighted sum of the orbital integrals of the lattice indicator
over the rational classes, and evaluates the weight there. The
discriminants of corresponding parameters have equal absolute value because
the roots of the second group are the roots of the first multiplied by
$p$-units. The centralizer measures matched by transport on Lie algebras
(`LeviTriple.MatchedMeasures`) differ from the paired measures of the
families (`PairedAt`) by one positive factor common to both members, which
accounts for the masses of the maximal compact subgroups of the
centralizers.

## The Laurent realization

`NgoFullLeviStatement` asserts that `Langlands.Ngo.NonstandardStatement`, in
universe zero, gives `LaurentPairedInput M k` at the full Levi pair of every
isogeny and common action, for every finite field $k$ satisfying
`GoodResidueCharacteristic ψ k`. The mathematical content is the
construction, from the two Laurent families and a pair of paired integral
parameters, of the local pair of
[LocalPair](../../Ngo/Nonstandard/LocalPair.md): the unramified models over
$k[[t]]$, the toral twists and their paired isomorphism, the integral
parameter and the cameral tori, together with the comparison of Ngô's
stable orbital integrals of the integral Lie tests (`MatchedLieIntegrals`)
with the stable values of the families, including the discriminant factors
and the comparison of `CameralHaar` with `PairedAt`.

## The reduction

`NonstandardUnitReductionStatement` asserts that
`Langlands.Ngo.NonstandardStatement` in universe zero and
`WeightedFacetIndependenceStatement` in universe zero give
`NonstandardUnitSumsStatement`. The latter hypothesis is the single-orbit
comparison of Waldspurger, *Endoscopie et changement de caractéristique :
intégrales orbitales pondérées*, §7.3 (p. 1812), at the hyperspecial facet,
which `FullLeviTransferStatement` uses. The three statements
`UnitRealizationStatement`, `FullLeviTransferStatement` and
`NgoFullLeviStatement` give `NonstandardUnitReductionStatement` directly:
take the bound of the realization, apply the field comparison with the
residue field of $F$ as $k$, and supply its Laurent hypothesis from Ngô's
theorem through the Laurent realization.
