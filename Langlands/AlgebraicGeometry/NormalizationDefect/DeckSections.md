# Decomposing normalization quotient sections

`Langlands.AlgebraicGeometry.Defect.deck_projections` gives the geometric
splitting used to count invariants in the free deck case of the cameral
normalization defect. This is an internal consequence of finite support and
of the transport law for the normalization quotient.

Let \(Y\) be a reduced curve family over an algebraically closed field
\(K\), with a finite group \(G\) acting over \(K\). Suppose that the action
lifts to a normalization \(\xi\) and that a homomorphism \(\delta:G\to D\)
to a finite group kills the stabilizer of each \(K\)-rational point of
\(Y\). Write \(Q=\xi_*\mathcal O/\mathcal O_Y\). The action \(a_g\) on
\(H^0(Y,Q)\) is pullback by the square attached to \(g^{-1}\). The theorem
gives a family of linear operators \(e_d\) on this space satisfying
\[
  \sum_d e_d=1,\qquad e_d e_i=0\ (d\ne i),\qquad
  a_g e_d=e_{\delta(g)d}a_g.
\]

The fibre over the unique point of \(\operatorname{Spec} K\) is isomorphic
to \(Y\), so the dimension hypothesis applies to \(Y\) itself. By
`NormalizationQuotient.outside_support`, the support lies outside the dense
open where the normalization is an isomorphism. The complement is finite
and consists of closed points by `SimultaneousNormalization.finite_compl`
and `SimultaneousNormalization.closed_compl`. Enlarge the support to a
stable finite set \(S\) by taking all translates.

Each closed point determines a unique rational point, so its stabilizer
also maps trivially to \(D\). Choose a representative of each orbit. For
\(x\in S\), choose \(b\) taking \(x\) to its representative and label \(x\)
by \(\ell(x)=\delta(b)^{-1}\). Comparing two such choices via the stabilizer
gives \(\ell(gx)=\delta(g)\ell(x)\).

The opens \(V_x=Y\setminus(S\setminus\{x\})\) are permuted by the action.
By `Modules.DerivedSections.sectionsRestrictPi_bijective`, restriction to
these opens identifies global sections with the product of the local
section spaces. Keep only the coordinates labelled \(d\) to obtain \(e_d\).
The first two identities follow componentwise. Naturality of
`normalizationQuotientTransport` shows that the restriction of a pullback
to \(V_x\) only depends on the input over \(V_{g^{-1}x}\). Its label is
\(\delta(g)^{-1}\ell(x)\), giving the third identity without using any
invertibility hypothesis on group orders.
