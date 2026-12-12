# The affine cotangent comparison at the identity

For an affine commutative group scheme $G$ over a field $k$, let $B$ be
`AffineCoordinates.hopfAlgebra G.toGrp` and $I$ the kernel of its counit.
`AffineIdentityCotangentStatement` asks for a family of $k$-linear equivalences

$$I/I^2 \simeq \Gamma(\operatorname{Spec} k,e_G^*\Omega^1_{G/k})$$

natural for every group homomorphism $f:G\to H$ over that field. On the
left `pullCotangent` applies `Ideal.mapCotangent` to the actual Hopf
pullback, which preserves the counit. On the right `omega` uses
`cotangentAtIdentity`, and the map is obtained by applying `sectionsFunctor`
to `cotangentMap`. This evaluates on the top open and restricts scalars
along $k\to\Gamma(\operatorname{Spec} k,\mathcal O)$, the inverse of
`Scheme.ΓSpecIso`. The equation is imposed on every class for $H$.
There is no smoothness, finiteness or characteristic hypothesis.

Fontaine, *Groupes p-divisibles sur les corps locaux* (1977), I §8.1,
printed p. 52, defines the algebraic cotangent space using the augmentation
quotient, here at $R=k$. Proposition 8.1 on p. 53 relates it to invariant
differentials and describes the full module of differentials by extension
of scalars. The source is `fontaine-1977-groupes-p-divisibles`, SHA-256
`72f60fd449eb18610d105d807e7cd21b596b7035fa99ae0743b1775f266202c8`.
The displayed comparison is a derived formulation using the fibre at the
identity. It combines the affine description of relative differentials
with `Algebra.AugmentationCotangent.cotangentEquivTensor` and specifies
naturality for the Library's two pullbacks. It makes no assertion about
the module of invariant differentials on the whole group.
