# Ordinary and descent coordinates on stable parameters

`parameterPairs` proves [`ParameterPairsStatement`](ParameterPairs.md) for
any given `Model A D` over a number field. The comparison concerns the entire
parameter space of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.1.1 (1)–(4), pp. 749–750. It uses the geometric origin
of VII.1.2, pp. 751–752, including the translation in the proof of the
proposition on p. 752. The source is
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## Pairs and actions

`Model.pairEquiv` keeps $\mu$ and packages each $\omega(\sigma)$ with its
proof of Weyl membership. Local constancy passes in both directions because
the inclusion is injective. By `Model.gal_apply`, the value of
$u\,\sigma(v)$ in the ambient automorphism group is
$u\,\mathrm{gal}(\sigma)\,v\,\mathrm{gal}(\sigma)^{-1}$, where
$\mathrm{gal}$ denotes the linear action on the torus. This gives the
cocycle law in each direction.

Write $Z_\sigma$ for `A.T.centralTwist D σ`. A normalizer lift of $w$
fixes this projected central element by `Carries.centralTwist`. Hence
`Model.base_apply` gives `Model.linear_action` for every torus parameter $m$,

$$
 Z_\sigma\,w(\mathrm{base}(\sigma)(m))
 = Z_\sigma\,w(Z_\sigma^{-1}\sigma(m)) = w(\sigma(m)).
$$

Taking $w=\omega(\sigma)$ gives the required comparison of actions.
At $m=\mu$ cancellation identifies the two fixing conditions. For a
positive parameter, [`basedAction`](OrdinaryParametersProof.md) handles
every geometric representative and every based lift. Galois transport
followed by conjugation preserves and reflects membership in the neutral
centralizer and induces the linear action on torus coinvariants.

## Transport and left corrections

`Model.carries_iff` applies `MW.Raw.carries_iff` and the same formula for
$u\,\sigma(v)$ to identify exact transport with transport of $\mu$ and
$w\omega(\sigma)=\omega'(\sigma)\sigma(w)$. At a fixed $\mu$,
`Model.cosets_iff` tests $\omega'(\sigma)\omega(\sigma)^{-1}$ in
$W(\mu)$. The forward implication uses `MW.Frame.has_representative` to
choose a lift. `Model.central_iff` identifies the subgroup for that lift
and, in the reverse implication, for every lift.

To separate `Related` into these two steps, the proof constructs the
intermediate pair with parameter $w\mu$ and cocycle
$w\omega(\sigma)\sigma(w^{-1})$ using
[`Chambers.transport`](ChamberFibreProof.md). This construction only needs
locally constant Galois orbits on Weyl elements. `Model.gal_locallyConstant`
lifts a Weyl element to a geometric point $n$ and uses
`StableIndexCount.smul_locallyConstant` on $\sigma n$. By
`Carries.galois_conj` and `Carries.unique`, equal translates of $n$ induce
equal Weyl elements. The remaining left multiplier lies in $W(w\mu)$.
Conversely, multiplying by the quotient of cocycles at this target recovers
`Related`. Thus `Model.related_iff` compares it with `ConjugateModulo`.

## Quotients

On positive pairs, [`mwParameters`](../TwistedElliptic/MWParametersProof.md)
identifies conjugacy with `ConjugateModulo` by VII.1.1 (4).
[`Pair.classOf_eq_iff`](ChamberParametersProof.md) then identifies conjugacy
with equality in the descent quotient. This makes the forward map of
`Model.stabEquiv` well defined and injective. For surjectivity, pull a
representative back along `pairEquiv` and take the positive representative
in its cosets given by VII.1.1 (3). Identity transport shows that the two
pairs have the same descent class. This equality also proves `phi_inv` for
any positive representative in those cosets. The argument requires neither
a rational realization nor a choice of descent chambers.
