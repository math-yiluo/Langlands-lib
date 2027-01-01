# Realizing the average of the two principal orientations

`mixedSourceOrientation` proves [MixedSourceOrientationStatement](MixedSourceOrientation.md).
The key is to extend the **pair** of induced Jacquet modules to the full group.
The character of this extension gives the sum of the two ordinary terms on
tests supported on the identity subgroup. Halving its composition row then
gives the average required by [Realizable](MixedSourceLevis.md).

Fix a standard label $q$ and an irreducible input $\pi$ for the full group $G$.
Write $H$ for its open identity subgroup and $q^*$ for `mate x.G q`. Let
$U$ and $V$ be the normalized inductions of the normalized Jacquet modules
of $\pi|_H$ for the charts at $q$ and $q^*$, respectively. The charts supply
admissibility through `indAdm`. Since `mate_mem` makes $q^*$ standard,
the finite length hypothesis applies to both modules.

## Extending the action

In `extend_pair`, let $\sigma$ be the diagonal action of $H$ on $U\times V$.
If $H=G$, pull $\sigma$ back along the inverse of the inclusion. In the other
case `Oriented` supplies an outside involution $\epsilon$ and a linear
isomorphism $e:U\to V$ intertwining the actions along
$\alpha(h)=\epsilon h\epsilon$. Set
$$
T(u,v)=(e^{-1}v,eu).
$$
Then $T^2=1$ and $T\sigma(h)=\sigma(\alpha(h))T$. For the first coordinate,
apply $e$ and use the intertwining law at $\alpha(h)$ together with
$\alpha^2(h)=h$. The second coordinate is the given law at $h$.
Thus [IndexTwo.extend](../../Representation/Aubert/Twisted/Extension.md)
gives a representation $\rho$ of $G$ restricting to $\sigma$.

## Computing the character

`pair_smooth` intersects open subgroups fixing the two coordinates.
In `pair_trace`, inclusion into the first coordinate and projection onto
the second give a short exact sequence of smooth $H$-representations
$$
0\longrightarrow U\longrightarrow U\times V\longrightarrow V\longrightarrow 0.
$$
Admissibility follows by exactness, using `commonCompactOpenBiInvariance`
with the empty family to find a compact open subgroup inside each open
subgroup. For finite length, the same maps on group algebra modules have
image equal to kernel, so both the Noetherian and Artinian conditions pass
to the middle term. Admissibility passes to $\rho$ by openness of $H$.
Finite length passes to $\rho$ because every chain of $G$-invariant
subspaces is also a chain of $H$-invariant subspaces.

For a test $f$ vanishing off $H$,
[`character_of_vanish_off`](../../Representation/Aubert/Twisted/IndexTwoCosets.md)
uses precisely the restricted Haar measure of `connected`. Identifying
$\rho|_H$ with $\sigma$ and applying `distribution_eq_add_of_isShortExact`
to the sequence above gives
$$
\Theta_\rho(f)=\Theta_U(f|_H)+\Theta_V(f|_H).
$$

Finally `pair_row` takes $\tfrac12$ times the
[composition row](../Classification/CompositionRow.md) of $\rho$.
This is a finitely supported row of full-group irreducible labels.
By `realize_compositionRow` and linearity, the same row realizes the
required average for every connected test. When $q^*=q$, the two equal
terms contribute twice and the factor $\tfrac12$ recovers the single term.
