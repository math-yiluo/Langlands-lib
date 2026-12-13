# The Witt-linear map on primitive covectors under field extension

Let \(k\to K\) be an extension of perfect fields of characteristic \(p\),
with \(p\) prime and the fields in a common universe. For a finite
commutative \(p\)-group scheme \(T\) over \(k\), denote by \(P_k(T)\) the
module `DieudonneCovectors.ofGroupScheme p k T.G` and by \(A_T\) the Hopf
algebra of its coordinates. With \(W(K)\) made a \(W(k)\)-algebra by the Witt
map of \(k\to K\), `primitiveBaseChangeMap` is the \(W(K)\)-linear map
\[
 W(K)\otimes_{W(k)}P_k(T)\longrightarrow P_K(T_K).
\]
Here \(T_K\) is the pullback `T.baseChange K`. For each \(j\ge 0\),
`primitiveBaseChangeMap_one_tmul_coeff` gives the coordinate at \(-j\) of
the image of \(1\otimes x\) as \(e_T(1\otimes x_{-j})\), where
\(e_T:K\otimes_k A_T\simeq A_{T_K}\) is `primitiveCoordinateEquiv`.

This map is derived from the affine scalar extension construction in the
spirit of Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter III,
no. 2.2, pp. 134–135, preceding Proposition 2.2 and in part (i). First
`primitiveTensorMap` sends primitive covectors semilinearly into the
primitives for \(K\otimes_k A_T\). Applying the covector map of \(e_T\)
then gives primitives for the actual pullback. To extend this composite,
restrict scalars on its target along the Witt map and apply
`LinearMap.liftBaseChange`. Evaluation on \(1\otimes x\) recovers the
semilinear composite by the unit law, and both constituent maps act on the
entries by definition. This construction needs no smoothness hypothesis and
makes no assertion of bijectivity.
