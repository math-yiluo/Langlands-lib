# Lifting norm-zero representatives through regular z-extensions

`ReductiveLattice.exists_zLift` lifts a norm-zero element of $\pi_1(\bar G)$
through the projection of some z-extension $H\to\bar G$ to a norm-zero
element of $\pi_1(H)$. Equality holds before taking any augmentation
quotient. This is an auxiliary calculation for Kaletha, *Rigid inner forms
of real and p-adic groups*, Ann. of Math. **184** (2016), §4.1 and
Theorem 4.11, using the regular kernels of
[LocalDuality.RegularKernelProof](../../LocalDuality/RegularKernelProof.md).

## Norms on a regular torus

Suppose $E/F$ splits the torus $Z$ and the characters have basis $b_{\tau,i}$
with $\sigma b_{\tau,i}=b_{\sigma\tau,i}$ for $\sigma,\tau\in\operatorname{Gal}(E/F)$.
Given an invariant cocharacter $x$, prescribe the pairings of $z$ with this
basis to equal those of $x$ at $\tau=1$ and zero elsewhere. Perfection of
the split lattice pairing supplies $z$. In pairing $\sum_\sigma\sigma z$
with $b_{\tau,i}$, the only possible nonzero term has $\sigma=\tau$.
Invariance of $x$ gives the desired value at that coordinate.
`regular_norm_finite` concludes by equality on the basis.

For the fixed field of an open normal subgroup, `regular_norm` extends the
calculation to the geometric cocharacters. The extension of cocharacters
is bijective and intertwines the two actions via restriction. This also
shows that the subgroup acts trivially. Surjectivity of restriction gives
invariance downstairs, and `KottwitzFields.norm_eq` transports the finite
norm back upstairs.

## Choosing the extension

`regularZExtension` supplies an auxiliary torus. Refine the level killing
the given representative so it also splits this torus. Norm vanishing
persists by `levelNorm_zero_refine`. The fixed field then yields a
z-extension whose kernel has the regular character basis above.

For this extension, `lift_regular` identifies its kernel on fundamental
groups with the cocharacters of $Z$ by `centralTorusFundamentalExactness`
and `torusFundamental`. These cocharacters are torsion-free, and the
fundamental group of $H$ splits at some level. Now `lift_norm_zero` from
[NormLattice](NormLattice.md) corrects the lift using the surjectivity of
the norm on invariant cocharacters.
