# The tangent space of the neutral twisted centralizer

`fixedTangent` proves [FixedTangentStatement](AlgebraicOrbit.md). Let $G$
be an affine group scheme over a field $F$, let $\theta$ be an automorphism
of $G$, and let $p\in G(F)$. Write $a=\operatorname{Int}(p)\circ\theta$.
Suppose $i:Z\to G$ represents the fixed subgroup functor of $a$, with $Z$
smooth and affine. For the inclusion $j:Z^\circ\to Z$ the equality of
subspaces of $\operatorname{Lie}(G)$ is

$$
\ker(1-da)=\operatorname{im} d(i\circ j).
$$

A tangent vector $x$ is a point $g$ of $G$ over $F[\varepsilon]/(\varepsilon^2)$
reducing to the identity. By [the definition of the differential](../../GroupScheme/Lie/KernelTargetMaps.md),
$da(x)$ is represented by $a\circ g$. Thus $x-da(x)=0$ exactly when
$a\circ g=g$. In Lean, one direction takes the underlying points of the
equal tangent vectors. The converse uses injectivity of `Additive.toMul`
and equality of subtype elements with equal underlying points. This
identifies the kernel with the tangent submodule of
[`endomorphismFixedSubgroup`](../../GroupScheme/EndomorphismFixedSubgroup.md) evaluated at $F$.

The proof applies
[`SubgroupFunctor.IsRepresentedBy.lie_eq_range_identityComponent`](../../GroupScheme/Cartan/LieInduction.md)
to identify that submodule with `neutralTangent i`. Indeed, a fixed $g$
factors through $i$ by representability. Its lift reduces to the identity
because $i$ is a monomorphism. Conversely, every tangent vector of $Z$
maps to a fixed point over the dual numbers. This gives the
[image of $di$](../../GroupScheme/Lie/SubgroupTangent.md). Finally $j$ is
an open immersion, hence smooth, so its [differential is surjective](../../GroupScheme/Lie/SmoothDifferential.md).
Composing $di$ with $dj$ therefore preserves the image.
