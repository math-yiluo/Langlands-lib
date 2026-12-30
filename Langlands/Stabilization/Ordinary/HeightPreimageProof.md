# Lifting the central height condition

`HeightRows.heightPreimage` proves `HeightRows.HeightPreimageStatement`
from [HeightRows](HeightRows.md). For each place in a finite set \(V\), let
\(x_v\) be an image of \(y_v\) under the auxiliary image relation. For an
elliptic datum with `EllipticImageCompatible T`, if the height of \(x\)
comes from \(\mathfrak a_Z\), the height of \(y\) comes from
\(\mathfrak a_{\widetilde Z'}\). The proof uses the character comparison,
injectivity, surjectivity and kernel inclusion supplied by
`EllipticImageCompatible`. It needs no further consequence of ellipticity.

## Comparing the projected heights

Lift the component labels of \(x\) to a global index \(i\) using `S.G.onto`.
For \(y\) use the designated auxiliary index. The lemma
`GlobalCentralTorus.domain_indices_any` in [HeightImageProof](HeightImageProof.md)
identifies each domain with its component domain. Matching rational characters
across global lifts preserves both the evaluated heights and the restrictions
to the common central torus. Thus the argument allows several global lifts
and works even when \(V\) omits infinite places.

Write \(f_*\) for `realCharacterDualMap` induced by a group morphism \(f\).
Let \(j_i:Z\to G_i\) and \(e:\widetilde Z'\to\widetilde G'\) be the central
embeddings, \(q:\widetilde Z'\to Z\) the central projection and
\(\pi:\widetilde G'\to G'\) the auxiliary projection. Write \(H\) for the
height of \(y\). Source membership gives \(z\in\mathfrak a_Z\) with
\((j_i)_*z=H_{G_i}(x)\). By surjectivity of \(q_*\), take \(b\) with
\(q_*b=z\).

For the character pullback \(p\) on component \(i\), write \(p^*L=L\circ p\).
`IsCharacterMap.height_eq` and `IsCharacterMap.central_eq` give the first and
last equalities in
\[
 p^*(\pi_*H)=H_{G_i}(x)=(j_i)_*z=(j_i)_*q_*b=p^*(\pi_*e_*b).
\]
The first equality sums the logarithms of the local character norms. The last
uses the commutative square `T.central.preimage` and compatibility of \(p\)
with restriction to \(Z\). Injectivity of \(p^*\) puts \(H-e_*b\) in
\(\ker\pi_*\).

## Correcting the lift

Let \(k:\widetilde C'\to\widetilde G'\) be the kernel embedding and
\(u:\widetilde C'\to\widetilde Z'\) the central inclusion. The kernel
inclusion in `EllipticImageCompatible` gives \(c\) satisfying
\(k_*c=H-e_*b\). By `T.central.inject_embed`, \(e\circ u=k\).
Using `realCharacterDualMap_comp_apply`, the corrected witness satisfies
\[
 e_*(u_*c+b)=k_*c+e_*b=(H-e_*b)+e_*b=H.
\]
This is the required auxiliary component domain condition.
