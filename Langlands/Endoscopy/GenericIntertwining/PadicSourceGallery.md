# Same-Levi products on the imaginary axis

`Langlands.Endoscopy.GenericIntertwining.PadicSourceGalleryStatement` states a
reduction for the source Levi in the p-adic case of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §1.7, Proposition 1.7.2 and Appendix A.6, pp. 151–156.
The reduction isolates the same-Levi composition law used with the classical
normalization. Its formulation in terms of flat extensions and chamber distance
is internal to the Library. The archimedean case is separate.

Let \(S\) be `parabolicsWithLevi std M` and let \(d\) be
`chamberDistance std M`. Assume the chamber distance axioms on \(S\). Use a
classical frame \(A\), Levi \(L\), block twists `wt` indexed by a finite type
\(\iota\), and data `pair` on the weights with continuous underlying finite
representations. For p-adic
conventions \(C\), let \(r_z(P,Q)\) be `normalizingFactor` with the resulting
`frameWeightData`. Every nonzero restriction \(\beta\) of a coroot to the
split center of \(L\) must satisfy \(\beta(\mathrm{wt}_i)\ne 0\) for some \(i\).

For \(z\in\mathbb C^\iota\), take inducing representations \(\sigma_z\) of
\(M\) and same-Levi intertwining maps \(I_z(P,Q)\) from the sections at \(P\)
to those at \(Q\). Fix a subgroup \(K\). Assume \(G=P K\), with \(P\)
here denoting its parabolic subgroup, and assume flat
extensions relative to \(K\) and \(\sigma\) for every \(P\in S\). Require the
following identities for members of \(S\) with \(d(P,Q)\le 1\).

* If \(d(P,R)=d(P,Q)+d(Q,R)\), then
  \(I_z(P,R)=I_z(Q,R)\circ I_z(P,Q)\) on a dense open set of parameters.
* On a dense open set of parameters,
  \(I_z(Q,P)\circ I_z(P,Q)=r_z(Q,P)r_z(P,Q)\,\mathrm{id}\).

These sets may depend on the triple or pair. Both conditions include the
diagonal. Assume also that a normalized value in the sense of
`SameLeviFamily.IsNormalizedValue` exists at every \(z\) with
\(\operatorname{Re} z_i=0\) for all \(i\).

The conclusion is `SameLeviFamily.SourceAxisLaws`. At each such parameter the
chosen normalized family \(H\) acts by the identity on the diagonal and satisfies
\[
H(Q,R)\circ H(P,Q)=H(P,R)
\qquad(P,Q,R\in S).
\]
There is no finiteness assumption on \(S\). Applications must supply the
normalized values and the two generic identities for the inducing data.
