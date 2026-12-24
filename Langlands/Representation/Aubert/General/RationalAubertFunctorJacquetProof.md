# Jacquet restriction of the connected Aubert dual

For a connected reductive group over a nonarchimedean local field $k$,
`rationalAubertFunctorJacquet` proves `RationalAubertFunctorJacquetStatement`.
Let $P=P_K$ be a standard parabolic with Levi $M$ and let $Q$ be its
opposite defined by the inverse of the chosen standard cocharacter. On the
full subcategory of finite-length smooth complex representations of $G(k)$
there is a natural isomorphism
$$
    r_P D_G \cong D_M r_Q.
$$
Both Jacquet functors are normalized. The result holds for every choice of
orders on the simple roots of $G$ and of the Levi scheme. The two functors
take values in smooth representations of the Levi subgroup of $G(k)$.

## The comparison on irreducibles

Write $E$ for pullback from that subgroup to the rational points of the
Levi scheme and $D_L$ for the Aubert functor on those points. Choose a lift
of `longestRep` for $K$ in the torus normalizer. On each cuspidal support
class the face comparison `rationalAubertFaceApp` gives a natural surjection
$$
    D_L E r_Q A \longrightarrow E r_P D_G A
$$
for finite-length $A$. Every irreducible $X$ belongs to such a class.
Applying `rationalAubertFace_exists` for every standard subset and
cocharacter supplies the surjections needed by `rationalAubertFace_length`.

Indeed, `rationalAubertExact` gives exactness on finite-length objects and
preservation of irreducibles. Hence $D_L$ preserves composition length
$\ell$, as does $E$. The surjection at $X$ gives
$\ell(r_P D_G X)\leq\ell(r_Q X)$. For the reverse inequality, take the
associated subset $K^*$ and the corresponding standard and opposite
parabolics $P^*,Q^*$ from `exists_oppositeJacquet_repLength`. Apply the
surjection there to the irreducible $D_G X$. Conjugation of Jacquet modules
and `rationalAubertSquare_of_irreducible` give
$$
  \ell(r_Q X)=\ell(r_{P^*}X)=\ell(r_{P^*}D_G^2 X)
  \leq \ell(r_{Q^*}D_G X)=\ell(r_P D_G X).
$$

## Naturality on finite-length representations

`rationalAubertJacquetIsoOfLengths` uses this equality and exactness to
extend equality of lengths by induction on composition length. The kernel
of each surjective face map then has length zero. The resulting
`rationalAubertFaceIso` retains the original face map as its forward arrow,
so its naturality follows from `rationalAubertFaceApp_natural`.
`rationalAubertFaceAssembly` glues these isomorphisms over association
classes of supports. Inverting the assembled comparison and applying the
inverse of $E$ gives the displayed direction with
$D_M=E^{-1}D_L E$, the functor `rationalLeviAubertFunctor`.

## Relation to opposite induction

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Definition B.2.2 and Theorem B.2.3(5), pp. 158–159, define the Aubert
dual and state the objectwise opposite-induction formula. The Jacquet
isomorphism proved here supplies the hypothesis of
`rationalAubertOppositeInductionStatement_of_jacquet`, which derives a
natural form of that formula for standard parabolics by adjunction.
