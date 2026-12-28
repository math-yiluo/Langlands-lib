# Rational images of ordinary endoscopic Lie algebra rows

`OrdinaryRationalImagesStatement` isolates the geometry of the rows used
in [change of Fourier data](OrdinaryChange.md). Let $F$ be a characteristic
zero nonarchimedean local field, $K$ an algebraic closure, and $G,S,H$
connected reductive groups over $F$. Fix an
[`OrdinaryContext`](../LieTrace/OrdinaryGeometry.md) $C$ and three kernels
for the same additive character satisfying `C.Compatible P R Q`. Assume
there is at least one pair of rational Lie algebra elements in $H$ and $S$
with an `ImageAt` witness. The statement asserts three conclusions.

1. The pinned cocharacter identification $\ell$ satisfies
   [`CarriesRoots`](OrdinaryRoots.md). Each coroot of $H$ maps to a coroot
   of $S$ whose corresponding root pulls back to the root of $H$.
2. A rational element $y$ in the Lie algebra of $H$ belongs to `C.Rows`
   exactly when some rational $z$ in the Lie algebra of $S$ admits
   `C.ImageAt y z`.
3. For each such pair, every rational $y'$ stably conjugate to $y$ admits
   `C.ImageAt y' z` with the **same** $z$. The charts and the admissible
   torus isomorphism may change.

Here $S$ is the quasi-split form. No conclusion asserts existence of an
image in the inner form $G$. Even if the fibre in $G$ is empty, the third
clause allows one to compare measures for the different rational classes
through a common centralizer in $S$.

## Origin of the formulation

This is an internal geometric statement. The hypotheses reflect two
separate issues in passing from pinned data to rational images. First,
matching coroots alone need not match roots, as illustrated in
[ordinary pairings](OrdinaryPairings.md). An actual rational image lets
one apply `CompatibleAt` to the whole Cartan. After transport to the
pinned tori, an invariant nondegenerate form $B$ determines the root
functional of a reflection with given coroot $v$ by
$2B(v,w)=\alpha(w)B(v,v)$. The equation follows by applying reflection
invariance to $v,w$, and $B(v,v)=0$ would put $v$ in the radical.

Second, admissibility of the initial rational map supplies a comparison
of the Galois actions up to changes of Weyl coordinates. The existence
direction of the second clause calls for rational realization of the
corresponding regular geometric classes in the quasi-split group. The
last clause expresses descent of the identification between centralizer
tori under stable conjugacy. This file states these assertions.
