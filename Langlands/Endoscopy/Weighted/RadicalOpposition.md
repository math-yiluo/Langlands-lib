# Opposite determinants for a toral Lie vector

The two lemmas `RadicalOpposition.centralizer_det` and `RadicalOpposition.factor`
provide the discriminant calculation for the [radical change of variables](ParahoricRadicalProof.md).
The argument uses the differentials of actual torus characters and works in arbitrary
characteristic.

## The centralizer and the weights

Let $G$ be connected reductive over a field $k$, let $\nu$ be a cocharacter, and
let $Z$ lie in the zero weight space of $\nu$ on $\mathfrak g$. Suppose a maximal
torus $j:T\to G$ represents the centralizer of $Z$. Write $N$ and $M$ for the sums
of the strictly positive and strictly negative weight spaces of $\nu$. Given stability
of these spaces under $A=\operatorname{ad} Z$, `centralizer_det` proves

$$
\ker A\subseteq\mathfrak g_0,\qquad D_{\mathfrak g}(Z)\ne 0,\qquad
\det(A|_M)=(-1)^{\dim N}\det(A|_N).
$$

Here $D$ is the determinant modulo the kernel. The cocharacter fixes $Z$ and
therefore factors through $T$. Since $T$ is commutative, it centralizes $\nu$.
Taking tangent spaces puts $\ker A$ in weight zero. Applying the tangent-space
description to $Z$ itself puts $Z$ in the image of $\operatorname{Lie}(j)$.

## The comparison over a splitting field

Over an algebraic closure the torus remains maximal and becomes split.
The weight decomposition for $T$ is an internal direct sum, and $A$ acts on
the $\alpha$-space by the differential of $\alpha$ evaluated at a lift of $Z$.
The image of $A$ is spanned by eigenvectors with nonzero eigenvalues. Thus $A$
maps its image onto itself, so its determinant there is nonzero. The lemma
`detModuloKernel_factor` identifies this determinant with $D_{\mathfrak g}(Z)$.
This argument allows distinct characters to have equal differentials.

For each weight, `HasRelativeRootSystem.negWeightSpaceEquiv` supplies an
isomorphism to its opposite weight space. The direct sum of these maps gives
an automorphism $S$ of the ambient vector space. Opposite differentials give
$AS=-SA$. Restricting characters along the factorization of $\nu$ groups the
weight spaces into sums, which $S$ again sends to the opposite sums. In
particular, $S$ takes the extended positive subspace onto the extended negative
subspace.

The proof transports the bracket through `Lie.schemeScalarExtension` on pure
tensors and then by additivity. The determinant modulo the kernel commutes with
this change of scalars by `detModuloKernel_baseChange` and conjugacy. For the
restricted determinants, `det_opposite` transports $S$ back to the tensor product
and restricts it to an isomorphism between the two extended subspaces. It
conjugates the negative of the positive restriction to the negative-weight
restriction. Taking determinants, using preservation of dimension and determinant
under scalar extension, and using injectivity of the field map proves the identity
over $k$.

## Block factorization

`factor` uses the block argument of [LeviDiscriminantProof](LeviDiscriminantProof.md)
with the signed determinant identity as a hypothesis. Let $e:\mathfrak l\to\mathfrak g$
be an injective Lie homomorphism, $Z=e(z)$, and suppose the ambient space is the
direct sum of the image of $e$, $N$, and $M$, with $N,M$ stable under $A$ and
$\ker A\subseteq\operatorname{im}e$. The sum map gives a linear equivalence from
$\mathfrak l\times(N\times M)$ to $\mathfrak g$. In these coordinates $A$ is the
product of $\operatorname{ad} z$ and its two restrictions. The last two together
are injective by the kernel hypothesis. Applying `detModuloKernel_prodMap` and
substituting the signed determinant gives

$$
D_{\mathfrak g}(e(z))=D_{\mathfrak l}(z)(-1)^{\dim N}\det(A|_N)^2.
$$

Over a nonarchimedean local field, taking the residue-normalized absolute value
and the nonnegative square root gives the corresponding formula for
`lieDiscriminantFactor` with multiplier $|\det(A|_N)|$.
