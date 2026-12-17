# Finite parity for the fixed-point Dieudonné realization

Fix the Harris signature charts, the finite Weil transition, an unramified
geometric chart, the period and a triple, as in
`HarrisKottwitzRegularVirtualEvenComparisonStatement`. Suppose that the algebra
is a division algebra and that the triple is virtually admissible.
`HarrisKottwitzFixedPointFiniteParityStatement` asserts the following for
**every** reference $Z$ of the rational type of the triple: if $[E:\mathbb Q]\,n$
is even, then there is a family $\beta$ of local differences
(`VirtualDifferences`) such that

* `Z.Differences compatibility U t (fixedPointDieudonne v) β` holds: the away
  changes of $\beta$ match the prescribed away class of the triple, and its
  change at $p$ gives `MatchesAtP` for the specified realization
  `fixedPointDieudonne v`, and
* `β.FiniteParity L` holds: the number of failed quadratic norm tests at the
  finite places, all scalar adjustments being one, is even.

Both conditions concern the same family $\beta$. The Dieudonné realization is
not quantified. It is `fixedPointDieudonne v`, the primitive finite source
with its chosen coherent dual. The fixed points of the regular geometric fibre
are compared with exactly this realization in `HarrisKottwitzFibreAtP`. In
`HarrisKottwitzRegularVirtualEvenComparisonStatement` the realization is
existentially quantified, so that statement does not give this one.

The statement imposes no condition in odd degree. In that case
`regularFibreEquiv_of_parity` obtains an unobstructed family for the same
realization from `VirtualAdmissible.primitive_differences` and
`VirtualDifferences.unobstructed_iff`.

## Provenance

This is a derived statement in the Library's formalization of Kottwitz,
*Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
(1992). In the proof of Lemma 18.1 (printed pp. 439–440), the local
differences between a reference and the prescribed local polarized classes
have a product obstruction. Kottwitz removes it by a global change of
polarization (§15, Lemma 15.2, pp. 425–429). In even degree the real scalar
cannot correct this obstruction (`VirtualDifferences.unobstructed_iff`). The
statement provides the required vanishing, in the form `FiniteParity`, for
the realization used by the fixed points of the regular fibre.
