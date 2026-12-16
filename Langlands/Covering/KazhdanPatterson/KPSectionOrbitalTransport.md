# Changing local fields in star orbital matching

Let $a$ be the topological group isomorphism between two general linear groups induced by a bicontinuous isomorphism of local fields. Consider two pairs of tests $(f,\widetilde f)$ and $(f',\widetilde f')$ for covers of the same degree $n$, with corrected star maps $S,S'$. Suppose that
$$
f'(a(g))=f(g),\qquad \widetilde f'(S'(a(g)))=\widetilde f(S(g))
$$
for all $g$. For instance, the second equality follows from transport by a cover equivalence satisfying `kpTwistedStarMap_ringEquiv`.

* `kpStarOrbitalMatch_transport` takes matching at every regular power for the first pair to matching at every regular power for the second pair.
* `hasKPSectionMatchedMeasure_pullback` takes matching with one nonzero regular right-invariant quotient measure at $a(x)$ for the second pair to matching with such a measure at $x$ for the first pair.

## Proof

The orbit homeomorphism `kpSectionOrbitEquiv` uses the identification of centralizers by $a$. Its inverse pushes a regular measure at $a(x)$ to a regular measure at $x$ and intertwines right translations. It preserves nonvanishing. Applying `twistedOrbitalIntegral_map_equiv` with the identity twists gives change of variables for the ordinary integrals.

By `kpTwistedStarMap_conj`, integrating a cover test at the star over the centralizer quotient of $x$ amounts to integrating its composite with $S$ on the ordinary orbit of $x$. This is `coverOrbitalIntegral_kpTwistedStarMap`, where the conjugation formula is applied to the chosen representative of each coset. Change of variables therefore identifies both integrals in the matching identity, and `kpWeylDiscriminantFactor_ringEquiv` identifies both weights. The first result also uses preservation of regular semisimplicity and surjectivity of $a$.

These are consequences of local change of variables and conjugation equivariance, with no requirement that the two covers have corresponding compact splittings.
