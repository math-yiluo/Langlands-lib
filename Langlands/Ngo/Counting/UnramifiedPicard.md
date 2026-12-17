# Unramified representatives for completed Picard classes

This is a presentation of the local quotient used in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Lemma 8.2.4 and Proposition 8.2.5
(printed pp. 143–144). It separates an issue of completion from the
component calculation in those results.

Let $F$ be a nonarchimedean local field, $U$ the fixed field of inertia
in its separable closure and $L$ the completion of $U$. Let $T$ be an
affine commutative group over $F$, locally of finite type, and $M$ a
smooth affine integral model with connected special fibre. The letter
$T$ here can denote a group more general than a torus.

For the natural embedding $i:U\to L$, `unramifiedPicardClass M i` extends
an affine point along $i$ and takes its class in $T(L)/M(\mathcal O_L)$.
`UnramifiedPicardStatement` says this map is surjective and its kernel
consists precisely of the points of $M(\mathcal O_U)$, expressed using
the identification of coefficient points with rational points after base
change. It intertwines each element of $\mathrm{Gal}(U/F)$ with the
induced action on the quotient for the extended automorphism preserving
integrality.

The formulation is derived from the local comparison. It allows a
homomorphism on $T(U)$, such as the Kottwitz map for a torus, to be
transported to the completed quotient once its kernel is identified.
It makes no periodicity assertion for all the points of $T(L)$.
