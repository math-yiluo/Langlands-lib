# The affine Springer condition on the original model

`SpringerOrbitTransportStatement` gives the coefficient compatibility used
when passing from the affine Springer fibre of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.2, to the Frobenius action on cosets in the
proof of Lemma 8.2.6, p. 144. It applies to an action with a reference
section defined over the original integral base.

Let \(R\) be a domain with fraction field \(F\), and \(A\) a domain with
fraction field \(E=K((t))\). Fix compatible towers \(R\to A\to E\) and
\(R\to F\to E\), and an isomorphism
\(b:\operatorname{Spec} K[[t]]\to\operatorname{Spec} A\) compatible with
the indicated generic points. Let \(N/R\) be a model of \(G/F\), acting
on an \(R\)-scheme \(V\) with section \(x\). The datum `springerFromModel`
pulls the action and the point first to \(A\) and then to the power series
disc, with the regular open pulled back from a chosen open of \(V\).
The integral orbit condition concerns the whole fibre.

`ExtendsTranslate` for \(i:Y\to D\) over the base asks for a group point
on \(Y\) with the specified underlying map and a point of \(V\) on \(D\)
restricting to the translate of \(x\) by that group point. Here
`modelPuncture` is \(\operatorname{Spec} E\to\operatorname{Spec} A\)
viewed over \(R\).

For \(g\in G(E)\), the loop of \(g\) satisfies `IntegralOrbit` precisely
when `ExtendsTranslate` holds on this puncture for the projection of
\(g^{-1}\) to \(N\) under the original generic identification. Thus the
extension can be tested by a map \(\operatorname{Spec} A\to V\) over \(R\).
Every \(F\)-automorphism of \(E\) preserving and reflecting membership in
the image of \(A\) preserves and reflects this integral orbit condition.
