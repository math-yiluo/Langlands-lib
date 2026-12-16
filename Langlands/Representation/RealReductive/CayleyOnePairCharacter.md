# Adjacent character identity at a single singular pair

Consider a connected group satisfying the connected real points hypothesis,
a θ-stable Cartan $\mathfrak h$ with a real root triple, and a parabolic
attached to $\mathfrak h$. Suppose the inverse Cayley Cartan $\mathfrak t$
is compact. Let the two nondegenerate unitary limits have parameter
$\lambda$ and positive systems $S\cup\{\beta\}$ and $S\cup\{-\beta\}$,
where $S$ contains neither sign and the compact coroot generator of $\beta$
is the inverse Cayley normal. Assume `IsSingularOnlyAt`, meaning that every
root pairing to zero with $\lambda$ belongs to $\{\beta,-\beta\}$.

`RealCartanRootTriple.exists_wallLeviSeries_character_identity` produces
an irreducible discrete series $\delta$ on the zero Levi, with the
`IsWallLeviSeries` and basic data properties, and regular character
functions for its normalized induction at zero and the two given limits.
For every regular point of the zero group it proves
$$
\Theta_{\operatorname{Ind}(\delta,0)}(g)
  = \Theta_{\delta_1}(g)+\Theta_{\delta_2}(g).
$$
The conclusion concerns character values. The hypotheses include the two
unitary limits and a finite enumeration of the quotient by the wall Levi
extension. Finiteness itself follows from `wallLeviExtension_finite`.

## Proof

The singularity condition implies regularity for roots vanishing on the
inverse Cayley normal because $\beta$ takes value $2i$ there. Thus
`exists_wallLeviSeries_with_adjacent_characters` gives the inducing series
and the comparison at compact points and on positive tubes.
`hasTwoCartanVanishing_of_adjacent` supplies polynomially bounded
expansions, Weyl wall matching, conjugation invariance and vanishing of the
difference on the compact and original regular Cartans.

The compact parameter is imaginary. The pair restriction therefore implies
`HasRealCorootValuesOnePair` by `hasRealCorootValuesOnePair_compact`.
Consequently `eq_zero_of_one_pair_of_weylMatching` reduces global vanishing
to one-step Cartans with compact inverse. By
`vanishesOnRegularCartan_of_common_inverse` we can take this inverse to be
$\mathfrak t$. Conjugates of $\mathfrak h$ are covered by the original
vanishing. For all other classes `hasEqualRankCartanSupport_of_induction`
and `vanishesOnRegularCartan_of_not_conj` give the comparison, using the
identification of the compact part of $\mathfrak h$ with $\ker\beta$ from
`isCompactPartKernel_of_generator`. This proves the identity on the regular
set.
