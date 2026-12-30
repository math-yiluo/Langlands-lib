# Smoothness of ordinary transfer tensors on the height domain

`Langlands.Stabilization.Ordinary.RealizedTests.smooth` proves
[`SmoothStatement`](RealizedTests.md) for every number field, global K-group,
central torus, character, system of transfer levels and finite set of places.
The statement assumes that the set contains the infinite places when testing
an elementary tensor. The proof compares the Library's
[joint plot condition](../../Endoscopy/Global/JointTests.md) with the
[local matrix coordinate condition](../Geometric/HeckeTests.md).

## Recovering a component from its matrix entries

Let $r:H\to A^\times$ be a closed embedding of groups into the units of a
finite-dimensional real Banach algebra. Fix $x\in H$. The lemma
`recoverClosedGroup` constructs a map $p:A\to H$ such that $r\circ p$ is
smooth as an $A$-valued map and $p(r(y))=y$ for $y$ near $x$.

By `LinearLieGroup.isExpLieAlgebra_of_isClosed`, the image has a Lie
algebra $L\subseteq A$. The exponential maps $L$ into the image, and the
local logarithm takes image points near $1$ into $L$. Choose a compact
neighborhood of $1$ inside this logarithm chart. By
`Analysis.exists_contDiff_cutoff_smul`, there is a smooth scalar cutoff $a$
which equals one on that compact set and makes $a\log$ smooth on all of
$A$. Write $P$ for `subspaceProj L`, a continuous real-linear projection.
For $z\in A$ put $u=r(x)^{-1}z$ and choose $p(z)$ satisfying
\[
  r(p(z))=r(x)\exp\bigl(P(a(u)\log u)\bigr).
\]
The right side belongs to the image for every $z$ and is globally smooth.
When $z=r(y)$ and $y$ is near $x$, the cutoff is one and $P$ fixes the
logarithm. The displayed value is then $r(y)$, so injectivity gives the
claimed identity.

For a reductive component over an archimedean completion $k$,
`affineLinearEmbeddingStatement` gives a closed algebraic representation
$\rho$. By `MatrixRepresentation.isClosedEmbedding_rationalMatrix`, its
rational matrix map satisfies the hypotheses above. The completion embedding
$c:k\to\mathbb C$ is isometric and real linear. Choose a real-linear left
inverse and apply it entrywise to arbitrary complex matrices. This is a
smooth map into the matrix algebra over $k$ and recovers every matrix whose
entries were embedded by $c$. Composing with $p$ gives `recoverComponent`.

The resulting family is a plot by `plotOfMatrix`. The identities
`Plancherel.rationalMatrix_eq_affineMatrix` and
`GaloisPointComparison.rationalCoeffEquiv_eq` compare the rational and
affine points. Smooth matrix values give smoothness into the units by their
open embedding. `GeneralLinear.coordinateSmooth_iff_contMDiff` and
`MatrixRepresentation.coordinateSmooth_of_postcomp` then give smoothness
of every regular evaluation over $k$. Composing these evaluations with $c$
gives precisely the coefficient convention of the joint tests.

## One plot for the whole archimedean product

`jointSmoothCoordinates` takes the disjoint union of all the matrix-entry
index sets at infinity. Each projection from the resulting complex vector
space to a single matrix's entries is smooth. Applying the corresponding
recovery map to each projection gives one plot in the product of the
components. Composing the given joint test with this plot gives a globally
smooth function $\varphi$ of all the entries. There are finitely many
infinite places, so the recovery identities hold simultaneously near the
chosen tuple. There the joint test agrees with $\varphi$ evaluated at the
embedded matrix entries.

## Restriction and finite factors

On each height component, projection to the archimedean tuple is continuous.
Pull back the preceding neighborhood and use the identity translation in
`GeometricTests.ArchEntry` for each entry. At a finite place,
`LocalTestData.smooth` gives local constancy. Pulling back along the
continuous coordinate projections and intersecting finitely many
neighborhoods fixes every finite value. On this intersection,
`LocalLabels.geometric_tprod` and `LocalLabels.prod_blocks` identify the
realized tensor with $\varphi$ times the constant product of these values.
This gives `GeometricTests.SmoothOnDomain` directly on the height domain.
