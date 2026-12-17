# Torus cohomology of a geometric Lie transporter

This construction supplies the class coefficient used in the rational Levi
expansion of Halleck–Dubé, [Definition 16.1 and Proposition 16.3, pp. 149–150](https://arxiv.org/pdf/2611.26750v1#page=149).
It uses the absolute Galois group and the [local duality](../LocalDuality/TorusDuality.md)
normalization. The comparison with the Frobenius invariant in that reference
and the conversion to a transfer factor are separate questions.

Let $M$ be affine and let $x$ lie in its Lie algebra over $F$. Suppose that
$j:T\to M$ represents the full Lie-element centralizer, with $T$ commutative.
In the regular application $T$ is a torus. For a coefficient field $K$,
`centralizerPoints` maps $T(K)$ into the stabilizer of the extended $x$.
The adjoint criterion for membership in the centralizer identifies the range,
and the monomorphism condition gives injectivity. `centralizerEquiv` is the
inverse isomorphism, equivariant by associativity of composition with a
coefficient map and with $j$.

For $K/F$ algebraic and $M$ locally of finite type, take the transporters of
[`GeometricLie`](GeometricLie.md) for a choice $A$ of representatives. For the
transporter $g=A(c)$, `classInvariant` takes the locally constant cocycle
$\sigma\mapsto g^{-1}\sigma(g)$ into $T(K)$ by this isomorphism and passes to
cohomology. Local constancy follows from `GaloisPoint.conjugate_isLocallyConstant`.
For an identification $d$ with the torsion cocharacter coinvariants and a
fixed dual element $\kappa$, `classWeight` applies the positive evaluation
of [`transporterWeight`](OrdinaryVariation.md). `classWeight_eq` expresses this
as $\kappa(d(\mathrm{classInvariant}(c)))$ with values coerced to $\mathbb C$.

`WeightStatement` concerns a nonarchimedean local field and its separable
closure. It asserts that two invariants coincide exactly for equal rational
classes, even with different choices of transporters. Assuming `TorusDualityAt`
for $T$, it also asserts finiteness of the class set and existence of a
normalized $d$ for which the weight equals a given complex unit precisely when
the [evaluation cup](../LocalDuality/TorusCup.md) gives that unit. This applies
even if the invariant in the cup uses a different choice of transporters. These
assertions are stated here. No duality result is assumed in the construction
of the cohomological class.
