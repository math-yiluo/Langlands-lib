# Adjoint rigidity for a split chart

Let $S$ be a split chart over a field $k$ and write $K$ for its algebraic
closure. The chart gives a group $G$ over $k$ and a split pinning of
$G_K$. The equivalence `SplitChart.geometricEquiv` takes a section of $G_K$
over $K$ to a geometric point of $G$. It first changes the test object by
`ringTestSelfIso`, then applies `Lie.affineBaseChangeEquiv`. This puts the
maximal torus of the pinning and the adjoint action of the chart in the
same coordinates. In particular the image of a torus section under the
inclusion corresponds to `S.point` of its affine point.

The two results below are consequences of the structure of the adjoint
quotient and density of Cartan conjugates. They are useful when a group
homomorphism on a special fibre is specified by its effect on the torus
and the adjoint action. They apply to abstract group homomorphisms on
geometric points.

## The kernel on geometric points

Over $K$, write $q$ for the quotient of $G_K$ by its scheme-theoretic
center. The proof chooses `Lie.finiteCoordinates` and tests the matrix of
the adjoint action on every vector in those coordinates. The matrix is the
identity for a point with trivial adjoint action. By
`IsAdjointQuotient.comp_adjointDesc`, its image by $q$ therefore lies in
the kernel of the descended representation. This latter representation
is finite by `IsAdjointQuotient.isFinite_adjointDesc`.

For a finite homomorphism with smooth connected affine source, conjugation
by a rational kernel point and the identity become equal after composition
with the homomorphism. `finiteHom_cancel` makes these two morphisms equal.
Evaluating on every test scheme gives membership in the scheme center.
As the adjoint quotient has trivial center, the original point lies in the
kernel of $q$, hence in the center of $G_K$. The proof transports this
conclusion using `Lie.kernelBaseChangeLinearEquiv_adjoint`. It only needs
this kernel calculation on geometric points.

When $k$ is finite of characteristic $p$, `SplitChart.eq_one_of_adjoint_of_pow`
shows that a point of the adjoint kernel killed by $p^n$ is the identity.
Indeed a central point lies in the centralizer of the pinned maximal torus,
which is the torus itself by `maximalTorusCentralizer`. The inclusion is
injective on points, so `pow_prime_pow_eq_one_iff_of_isTorus` applies.

## Determination of a homomorphism

`SplitChart.hom_ext_of_adjoint` holds over any field $k$. Suppose $f$ and
$g$ are endomorphisms of $G(K)$ agreeing on the chart torus and satisfying
$\operatorname{Ad}(f(x))=\operatorname{Ad}(g(x))$ for every $x$. The kernel
calculation makes $g(x)^{-1}f(x)$ central. Commuting this element past $g(t)$
for a torus point $t$ gives equality on $xtx^{-1}$.

The maximal torus is a Cartan subgroup by self-centralization.
`CartanConjugacyDensity.exists_isOpen_dense_subset_range_conjugation`
gives a dense open set in the image of the conjugation morphism. A smooth
connected group over a field is irreducible, so
`SplitExistence.exists_mul_mem_open` writes each rational point over $K$
as a product of two points lying in this open set. Since $K$ is
algebraically closed, `HomogeneousClosedImmersion.exists_rational_lift`
lifts each factor through the conjugation morphism. The equality on torus
conjugates therefore gives equality on the whole group.
