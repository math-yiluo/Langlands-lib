# Normalized regular orbital integrals

`OrbitalsProof.orbitals` proves [`OrbitalsStatement`](Orbitals.md). Let
$G$ be connected reductive over a nonarchimedean local field $F$ of
characteristic zero. Fix a kernel with coherent centralizer measures and
a Schwartz–Bruhat function $f$ on the Lie algebra. At a regular semisimple
point $X$ we use the kernel's quotient measure $\nu_X$ and write
$$
J(X,f)=|D(X)|_F^{1/2}\int_{G_X(F)\backslash G(F)}
  f(\operatorname{Ad}(g^{-1})X)\,d\nu_X(g).
$$
We extend this function of $X$ by zero off the regular semisimple locus.

## The bound on one Cartan

Fix a regular semisimple $X$ and consider regular semisimple $Y$ with
$G_Y(F)=G_X(F)$. Such $Y$ lie in the Cartan $\mathfrak t_X$ of $X$.
If $J(Y,f)\ne 0$, the orbit of $Y$ meets the support of $f$. Hence
[`CartanProper.cartanProperness`](CartanProper.md) puts all such $Y$
with nonzero integral in a compact subset of $\mathfrak t_X$.

At **every** point of this compact set, including singular points,
[`orbitalLocalBound`](OrbitalLocalBoundProof.md) gives a neighbourhood
on which the integrals for these $Y$ are bounded. This is where the
estimate for the volume of a Cartan saturation enters the proof.
[`orbitalBoundReduction`](OrbitalBoundReductionProof.md) takes a finite
subcover, sums the positive parts of the corresponding bounds and takes
the maximum of this sum and $1$. This gives a positive constant for the
fixed centralizer.

## Passage to the Lie algebra

[`OrbitalsProof.orbitals_of_orbitalBound`](OrbitalsReductionProof.md)
applies this estimate to a finite family of representatives of the rational
conjugacy classes of regular centralizer tori. By conjugation invariance,
one plus the sum of these bounds works for all regular semisimple points.

The same theorem supplies the other four assertions. The closed orbit
embedding pulls the test back to a compactly supported continuous function
on the quotient, giving absolute convergence. Coherence transports the
quotient measure under conjugation, giving [invariance](OrbitalConvergence.md).
Near a regular semisimple point, compactness modulo the stabilizer makes
local constancy of the test uniform over the relevant conjugators on the
Cartan. The discriminant factor is locally constant there, and nearby
points in the Lie algebra are conjugate to nearby points of the Cartan.
This proves [local constancy](OrbitalVariation.md) in the ambient space.
Finally, Cartan properness confines the nonzero locus on each Cartan to
a compact set. That set is closed, so it also contains the support of the
zero extension, even where the support meets the singular locus.
