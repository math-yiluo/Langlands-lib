# The split adjoint quotient of GL₂ and its field coordinates

`Langlands.Stabilization.Descent.pgl2Quotient` proves
[`PGL2QuotientStatement`](PGL2Quotient.md). The construction is internal to
the projective involution example. The proof first applies
`adjointQuotientExistence` to the connected reductive group $\mathrm{GL}_2$
over $\mathbb Q$, using `GeneralLinear.isConnectedReductiveStatement`.
The remaining assertions hold for **every** adjoint quotient
$q\colon \mathrm{GL}_2\to G$ in the sense of `IsAdjointQuotient`.
In particular, the adjointness hypothesis supplies connected reductivity of $G$.

## The image of the diagonal torus

Apply `split_image` to the diagonal torus $T$ of $\mathrm{GL}_2$. It is
split by construction and maximal by `GeneralLinear.isMaximalTorus_diagonalTorus`.
`IsSplitTorus.fppfImage` factors its map into $G$ through a split torus $D$
with a closed inclusion $D\hookrightarrow G$ and an fppf projection
$T\to D$.

To prove that $D$ is maximal among all tori, extend this square to
$\overline{\mathbb Q}$. Both ambient groups remain connected reductive by
`connectedReductiveFieldExtensionStatement`. The quotient stays flat and
surjective, the projection stays surjective, and the inclusion stays closed.
`maximalTorusBaseChange` gives maximality of the extended $T$. The maximal
torus clause of `algClosedQuotientSubgroupImage` then gives maximality of
the extended $D$. Applying `maximalTorusBaseChange` in reverse yields
maximality over $\mathbb Q$.

By `maximalTorusCentralizer`, $D$ is its own centralizer in $G$ on all test
schemes. Its closed inclusion therefore represents the centralizer of a
split torus by a torus. `IsSplitTorus.isQuasiSplit_of_torusCentralizer`
gives quasi-splitness of $G$.

## Lifting points and identifying the coordinates

Let $k$ be any field over $\mathbb Q$. To lift points of $G(k)$, the proof
uses the full kernel of $q$. `GeneralLinear.range_scalarTorus_eq_center`
identifies it with the image of the closed central scalar inclusion
$\mathbb G_m\hookrightarrow\mathrm{GL}_2$. The scalar torus is induced
(`induced_scalar`). Indeed, take the trivial Galois extension of $\mathbb Q$.
The torus is split there, so its character lattice is free and every basis
vector is fixed by the trivial Galois group. The fppf quotient with this
kernel satisfies the hypotheses of `inducedTorusQuotientPointSurjectivity`.
This supplies the surjectivity of $q$ on $k$-points in `field_surjective`.

The lemma `center_points` compares the scheme-theoretic centre on a test
scheme $U$ with the abstract centre of the group of $U$-points. For the
nontrivial implication, `GeneralLinear.pointsEquiv` transports a central
point to a central invertible matrix over the global sections of $U$.
Such a matrix is scalar by `GeneralLinearGroup.center_eq_range_scalar`,
so `GeneralLinear.mem_center_iff_scalar` gives scheme-theoretic centrality.
The converse follows by testing commutation on $U$ itself.

Write $e$ for `GeneralLinear.affinePointsEquiv` on $k$-points. The
homomorphism $f=q(k)\circ e^{-1}$ from invertible matrices onto $G(k)$
has kernel the matrix group centre by `center_points` and the kernel
criterion for $q$. Thus `QuotientGroup.liftEquiv` gives an isomorphism
$d\colon\mathrm{PGL}_2(k)\to G(k)$ with $d([g])=f(g)$, using Mathlib's
definition of the projective group as the quotient by the centre.
`coordinates_of_quotient` takes the inverse of $d$. The equality
$d([e(x)])=q(k)(x)$ follows from $e^{-1}(e(x))=x$, giving precisely the
required coordinate formula.
