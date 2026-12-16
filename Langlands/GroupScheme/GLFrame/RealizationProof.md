# From affine frames to scheme torsors

`Langlands.GroupScheme.GLFrame.realization` proves `RealizationStatement`
by applying `realization_of_representation` to the affine fppf coordinates
provided by `Langlands.GroupScheme.GLFrame.representation`.

`Langlands.GroupScheme.GLFrame.realization_of_representation` derives
`RealizationStatement` from `RepresentationStatement`. The argument is internal
to the frame construction. Its geometric input is the description of morphisms
over an affine base by natural maps on affine points in
`Langlands.AlgebraicGeometry.AffinePointGluing`.

Fix a commutative ring $R$ and a finite projective $R$-module $P$ of constant
stalk rank $r$. For an $R$-algebra $S$, a frame is an isomorphism
$x:S^r\to S\otimes_R P$. An invertible matrix $a$ acts by
$a\cdot x=x\circ a^{-1}$, where matrices act on columns. This is a left
action since $(ab)^{-1}=b^{-1}a^{-1}$. For two frames $x,y$, the equation
$a\cdot x=y$ determines the automorphism $a^{-1}=x^{-1}\circ y$ of $S^r$.
`RealizationProof.unique_translate` uses the equivalence between invertible
matrices and linear automorphisms to obtain existence and uniqueness of $a$.

## Changing the test algebra

For $g:S\to T$ and $v\in S^r$, `restrict_vector` computes the restricted frame
on $g(v)$ as the image of $1\otimes x(v)$ under the comparison

\[
 T\otimes_S(S\otimes_R P)\longrightarrow T\otimes_R P.
\]

This follows from the tensor product formula for the standard frame. The
vectors $g(v)$ include the coordinate basis, so testing on them detects
equality. Applying $g$ entrywise commutes with matrix multiplication on
vectors and with inversion of units. Hence restricting $a\cdot x$ gives the
action of $g(a)$ on the restricted frame. Naturality of the tensor comparison
shows that restriction also commutes with postcomposition by a scalar-extended
module isomorphism. `restrictAlg_act` and `restrictAlg_map` transport these
identities along the equality of structure maps for an algebra morphism.

## The action and the shear

For coordinates $C$ representing frames, put $X=\operatorname{Spec} C.A$ over
$\operatorname{Spec} R$. Full faithfulness of `algSpec` and `C.point` give the
bijection `points` between $X(S)$ and frames. Its naturality follows from
`C.natural`. The structure map of $X$ is flat and surjective by faithful
flatness, and locally of finite presentation by finite presentation.

Write $G=\mathrm{GL}_{r,R}$. On affine points of $G\times_R X$, read off
the matrix by `GeneralLinear.affinePointsEquiv` and act on the corresponding
frame. Naturality gives a scheme morphism by `exists_over_hom`. Its identity
and multiplication laws hold on all tests since `over_hom_ext` reduces them
to affine tests. `schemeActionOfPointLaws` then supplies the module object in
the slice category.

The unique translating element $d(x,y)$ on affine tests is natural by
uniqueness. In `shear` it therefore defines a morphism
$\delta:X\times_R X\to G$. For points $x,y$ on any scheme over the base,
$\delta(x,y)\cdot x=y$ and uniqueness of this translate both follow by testing
on affine points. By `ModObj.isIso_leftSMul_iff` this proves invertibility of
$(a,x)\mapsto(a\cdot x,x)$, completing the torsor construction.

## Functoriality

An isomorphism $P\to Q$ acts on frames by postcomposition after extending
scalars. The same gluing argument gives its scheme map, and testing on
affines proves the identity and composition laws. The inverse module
isomorphism thus induces the inverse scheme map. Postcomposition commutes
with inverse precomposition, which proves equivariance on affine tests and
hence on all tests. `toTorsor` packages these arrows into a functor.

`ofCoordinates` evaluates the point bijections at the algebra structures
given by the specified ring maps. A further ring map defines `changeTest`
for the composite structure, so the restriction formula is the required
naturality in `Realization`. The action and arrow formulas give its other
two compatibility conditions. Choosing coordinates for each module gives the
simultaneous construction for every ring and rank, including rank zero.
