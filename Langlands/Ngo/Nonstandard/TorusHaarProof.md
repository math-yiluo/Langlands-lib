# Matching Haar measures on paired local tori

`Langlands.Ngo.Nonstandard.torusHaar` proves
[`TorusHaarStatement`](TorusHaar.md). Let $T$ and $U$ be tori over a
nonarchimedean local field $F$ of residue characteristic $p$. Assume that
$p$ divides neither of the two [lattice indices](PadicComparison.md)
for $\psi$ and that the rational pullback
$\psi^*$ intertwines the Galois actions in the supplied integral coordinates.
Every Haar measure on either side then determines a unique partner. Each
morphism representing $n\psi^*$ with $(p,n)=1$ gives the same matching relation.

The local normalization comes from the paragraph before Theorem 1.12.7 in
[Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
p. 25, and Remark 17.7 of
[Halleck-Dubé, *The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1),
p. 173. One compares masses through a local isomorphism on compact open
subgroups. No volume is prescribed for the maximal compact subgroup of
either torus. The proof uses pro-$p$ groups to obtain the local isomorphism.
The geometric identification of the character data of regular centralizers
is separate from this measure comparison.

## Topology and powers

On each group of rational points the proof uses `rationalPointTopology`
and its Borel measurable space, exactly as in `pointMeasure`. Smoothness of
the tori gives local finite type. Together with affineness this allows the
use of `rationalPoint_isTopologicalGroup`, `rationalPoint_t2Space`,
`rationalPoint_locallyCompactSpace` and `rationalPoint_secondCountableTopology`.
The induced homomorphisms are continuous by `continuous_rationalPointMap`.

The helper `points_nsmul` evaluates the sum of $n$ copies of a morphism $a$
using `CharacterBlockKernelGeneration.rationalPoints_map_sum`, giving
$(na)(x)=a(x)^n$. The helper `points_comp_power` combines this identity with
functoriality. If $g\circ f$ is $n$ times the identity morphism, then
$g(f(x))=x^n$ on rational points.

## Independence and unique partners

Choose an [integral model](TorusIntegralModelProof.md) of $U$. Its level-one
[congruence subgroup](../../GroupScheme/IntegralModel/CongruenceProP.md) is
open and pro-$p$, hence compact. The [pro-$p$ power result](ProPPowerProof.md)
makes every power prime to $p$ bijective on that subgroup.

For representatives $a,f:T\to U$ with respective multipliers $m,n$ prime
to $p$, [cross multiplication](TorusMultipleProof.md) gives $na=mf$. Thus
$$
 a(x)^n=f(x)^m\qquad(x\in T(F)).
$$
By [`haarPower`](HaarPowerProof.md), matching along $a$ is equivalent to
matching along $f$. In particular any witness $a$ for `PairedHaar` gives a
match along the specified $f$. Conversely a match along $f$ supplies its own
witness.

Finally [realization in both directions](TorusRealizationProof.md) gives $f$ and
$g$ with a common multiplier $n$ prime to $p$ and both composites equal to
$n^2$ times the identity. Apply the [local field criterion](LocalFieldIsogenyProof.md)
with the two integral models and exponent $n^2$. It gives a compact open
subgroup on which $f$ is injective with open image. Now
[`haarTransport`](HaarTransportProof.md) gives existence and uniqueness for
matching along $f$, starting with a Haar measure on either side. The equivalence
proved above transfers both conclusions to `PairedHaar`.
