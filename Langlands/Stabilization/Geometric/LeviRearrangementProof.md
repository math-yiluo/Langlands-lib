# The stabilizer calculation for the Levi rearrangement

`Langlands.Stabilization.Geometric.leviRearrangement` proves
[`LeviRearrangementStatement`](LeviRearrangement.md). The proof only counts
finite groups. Its private lemmas are in the namespace `LeviPairOrbit`. The
notation follows the statement page.

## Two counting facts

For the marked point of a `MarkedAction`, orbit–stabilizer
(`MulAction.orbitProdStabilizerEquivGroup`) gives
$|\text{orbit}|=|\text{group}|/|\text{stabilizer}|$ (`orbit_size`). For a
surjective homomorphism, the order of the source is the order of the kernel
times that of the target (`exact_size`, from
`Subgroup.card_ker_mul_card_of_surjective`). All groups are finite, so their
orders are nonzero (`card_ne`). With the positivity of $z_G$ and $z_R$, this
lets `field_simp` clear the denominators below.

## Weyl normalization

Apply both facts to the action of $W_0^{G^*}$ on the Levis and to the
surjection `project` of the stabilizer of $R$ onto $W(R)$, whose kernel has
order $|W_0^R|$. Then (`weyl`)
$$
 |W_0^{G^*}\cdot R|\,\frac{|W_0^R|}{|W_0^{G^*}|}
 =\frac{|W_0^{G^*}|}{|W_0^R|\,|W(R)|}\,\frac{|W_0^R|}{|W_0^{G^*}|}
 =|W(R)|^{-1}.
$$
This is the first conjunct. The same calculation works for the primed groups.

## The pair equality

On the left (`left`), regroup $|\mathrm{Left}|$ times the left weight as
the outer orbit size times the group coefficient, multiplied by the Levi
orbit size of $G'$ times its Weyl ratio. By `weyl` the second product is
$|W'(R')|^{-1}$. In the first product the outer orbit size cancels
$|\operatorname{Out}_G(G')|$ and leaves the stabilizer order
$|\operatorname{Out}_G(G')_{R'}|$ in the denominator. Its product with
$|W'(R')|$ is $|\operatorname{Out}_G(R')_{G'}|$ by the surjection `forget`
and the isomorphism `inner` of its kernel with $W'(R')$.

On the right (`right`), `weyl` turns the Levi orbit size of $G^*$ times its
Weyl ratio into $|W(R)|^{-1}$. Multiplying by the relative Weyl orbit size
leaves $|W(R)_{R'}|^{-1}$. The surjection `restrict` shows that
$|W(R)_{R'}|\,|\operatorname{Out}_R(R')|=|\operatorname{Out}_G(R')|$, where
the second factor comes from the Levi coefficient. The order
$|\operatorname{Out}_G(R')|$ cancels against the numerator of the extension
orbit size, and the extension coefficient cancels $z_R$. Both sides therefore
give
$$
 \frac{k}{z_G\,|\operatorname{Out}_G(R')_{G'}|},
$$
and `pair_count` is the second conjunct. This computation does not divide by
$k$, which may be zero.

## The two sums

Let $\pi:I\to P$ be a family of labels whose fibres are identified with finite
types $T(p)$, and let $s$ be finitely supported on $P$. The summand
$i\mapsto a(\pi i)\,s(\pi i)$ is supported in the union of the fibres above
the support of $s$. These fibres are finite and pairwise disjoint, and the
summand is constant on each of them. Hence the summand has finite support and
(`sum_orbits`)
$$
 \sum_{i\in I}a(\pi i)\,s(\pi i)=\sum_{p\in\operatorname{supp}s}|T(p)|\,a(p)\,s(p).
$$
If $|T(p)|\,a(p)=|U(p)|\,b(p)$ for every $p$, the two sums over the labels
agree (`rearrange`). The orbits of finite groups are finite (`finite_orbit`),
so the types `Left` and `Right` are finite.

The third conjunct applies `rearrange` with $T=\mathrm{Left}$,
$U=\mathrm{Right}$ and `pair_count`. For the fourth, $T(p)$ and $U(p)$ are the
Levi orbits of the two Weyl actions. By `weyl` both multiplied weights are the
reciprocal orders of the relative Weyl groups. These are equal because the
groups are isomorphic.
