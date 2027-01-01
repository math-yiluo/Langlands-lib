# Evaluation by inversion

For a topological group $G$ write $D$ for [smooth regular Hom](RegularExt.md).
Its vectors in $D(X)$ are left intertwiners with smooth orbit under right
translations. `regularHomVal` views such a vector as an intertwiner. The
double-dual evaluation in this module has the formula

$$
  e_X(x)(f)(g)=f(x)(g^{-1}).
$$

Inversion exchanges the two translation actions. In `regularEvaluationMap`,
`inversionTests_rightTests` gives equivariance in $f$. The intertwining
property of $f$ and `inversionTests_leftTests` give equivariance in $x$.
Thus the open stabilizer of $x$ fixes its image, and `smoothLift` restricts
the codomain to the smooth vectors. Naturality is precomposition on both
sides of the formula. This gives `regularEvaluation` on the entire smooth
category, with no finite generation assumption.

Evaluating twice in $D(e_X)e_{D(X)}$ inverts the group variable twice.
`regularEvaluation_triangle` deduces the identity, which also gives the
opposite triangle. The resulting `regularHomAdjunction` makes $D$ a right
adjoint and hence left exact. When $G$ is also locally compact, Hausdorff
and totally disconnected, `regularExtZeroIso` applies Mathlib's
`Functor.rightDerivedZeroIsoSelf` to identify smooth Ext in degree zero
naturally with $D$.

## The finite projective statement

`RegularProjectiveDualityStatement` states that for such a group, if $X$
is projective in the smooth category and finitely generated over
$\mathbb C[G]$, then $D(X)$ is again finitely generated projective and
$e_X$ is an isomorphism. This last assertion is a statement only. It
extends the projective duality of Bernstein, *Representations of
p-adic Groups*, notes by Rumelhart, IV §5.1, pp. 99–100, Definition 32
and the accompanying discussion, to the explicit left-action convention
above. The formulation uses arbitrary locally compact Hausdorff totally
disconnected groups since compact-open permutation modules give the
basic projectives in this generality. The adjunction and degree-zero
comparison are consequences of the displayed evaluation formula and
ambient projective resolutions.
