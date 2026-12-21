# Proof of the transfer of the selected translate estimate

`characterTranslate` proves `CharacterTranslateStatement` assuming the
canonical estimate `LevelSelectedTranslateEstimateStatement`. It applies
to any continuous unitary character $\chi$ trivial on $G(\mathbb A_F)^1$
and arbitrary labels $\nu,c$ on the twisted action. The motivating case
is the normalization by the split central character in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2
(`moeglin-waldspurger-2016-twisted-stabilization-2`), X.5.1, printed
pp. 1204–1206. The transfer is a derived step for the selection on
pp. 1205–1206, before the additional Fourier twist by $\lambda$ on p. 1206.

## Moving the character to the test

For any subspace $W$, `translateSpace_characterTwist` identifies the
translate space of $f$ for $\chi\rho$ with that of $\chi f$ for $\rho$.
For a relation among left translates indexed by $k_i$, use
$$
\sum_i c_i \chi(k_i)(\chi f)(k_i^{-1}y)
   = \chi(y)\sum_i c_i f(k_i^{-1}y).
$$
Thus a relation for $f$ gives one for $\chi f$ with coefficients
$c_i\chi(k_i)$, exactly the rescaling in $\sum_i c_i(\chi\rho)(k_i)x$.
The inverse character gives the reverse inclusion.

When the complex-valued character is almost everywhere strongly measurable,
its conjugate is too, so the inverse twist preserves integrability.
Multiplying each approximant of $\chi f$ by $\chi^{-1}$ preserves its
translate dimension by the preceding equality and preserves the pointwise
error norm by unitarity. Both bounds keep the same constants and exponent.
Applying the argument twice with inverse twists
gives `hasTranslateEstimate_characterTwist`.

## The adelic factors

At infinity `smooth_infinite_character` applies automatic smoothness of
continuous homomorphisms to the units of the finite-dimensional real
algebra $\mathbb C$, followed by the smooth inclusion of the units.
At a finite place the image of $L_p$ under `ofPlace` is compact and
therefore lies in $G(\mathbb A_F)^1$. Constancy of the local character on cosets of $L_p$
gives a locally constant multiplier for Schwartz–Bruhat tests.

On the support of the outside indicator, peel off the retained coordinates
by induction and remove the archimedean component. What remains lies in
the compact outside subgroup, where $\chi$ is one. This factors $\chi f$
as `restrictedAdelicTest` with the same outside indicator. Its new factors
are the products with the local restrictions of $\chi$. The infinite
factor remains smooth and compactly supported. The measure remains
`Measure.haar`.

## Undoing the shift of the labels

Put $\ell=d(\chi\circ\mathrm{ofInfinite})$ at the identity. Take the
canonical labels $\nu'=\nu\circ\mathrm{centerShift}(-\ell)$ and
$c'(g)=\chi(g)^{-1}c(g)$. The identity `centerShift_neg` applied to
$-\ell$ shows that the forward shift of $\nu'$ gives $\nu$. Pointwise
cancellation gives the corresponding identity for $c$. Consequently
`selectedSubspace_characterTwist_of_contMDiff` identifies the requested
closed subspace with the one for `levelSelectedParts` at $\nu',c'$.
Apply the given `LevelSelectedTranslateEstimateStatement` to $\chi f$
with those labels, and transfer the estimate back to $f$.
