# Relative modified Tamagawa numbers under a covering

`CoveringLeviRatioStatement` gives the scalar comparison used in the Levi
induction of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.4.4 (7)–(11), pp. 803–806. The modified numbers use
the covolume convention of VII.4.1, pp. 795–796.

`Square` presents the character groups of the dual centres in the two
Levi pairs $(G,M)$ and $(G^\flat,M^\flat)$ over a number field. The
restriction maps are equivariant surjections. The covering map on the
Levi side is injective and identifies their kernels. The common kernel
has a permutation basis indexed by the omitted simple roots. All four
Galois actions have open kernel. These are hypotheses on the square.

The first assertion compares the localization kernels `kerOne` in each
Levi pair by additive equivalences, as in VI.6.1 and `CentreLocalization`.
It also compares the two relative lattices of `CoveringLeviIndex`.
`Realizes` places them in one finite dimensional real inner product space
by integral linear isomorphisms compatible with the covering map.
Writing $c(H)$ for the order of the component group of the Galois-fixed
dual centre, the conclusion is

$$
 L^\flat\subseteq L,\qquad
 \frac{\operatorname{covol}(L^\flat)}{\operatorname{covol}(L)}
   =\frac{c(G)c(M^\flat)}{c(M)c(G^\flat)}.
$$

`Measures` takes the unmodified numbers from `Coefficient.tauOne` and
divides by the four absolute covolume factors. It assumes that the two
relative covolumes enter these factors with the same nonzero scale. The
product decompositions $G^\flat=Z\times G^\star$ and
$M^\flat=Z\times M^\star$ enter through a common nonzero factor
$z=\tau'(Z)$. The real scalar hypotheses require nonvanishing where
needed and impose no sign conditions.

The second assertion gives nonvanishing of all four modified numbers
for $G,M,G^\star,M^\star$ and the equality
$$
  \tau'(G)^{-1}\tau'(M)
   =\tau'(G^\star)^{-1}\tau'(M^\star).
$$
The distribution comparison also requires the geometric expansion and
compatibility of weighted orbital integrals.
