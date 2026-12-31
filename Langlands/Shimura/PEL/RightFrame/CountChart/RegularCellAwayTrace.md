# A single endomorphism for the product-level trace difference

`exists_regularCellAwayTrace` proves
[`RegularCellAwayTraceStatement`](RegularCellAwayTraceStatement.md).
The input is a smooth admissible complex action \(X\) with a commuting group
action. The finite adelic group has coordinates \(G\times H\). The local group
at the comparison prime \(p\) has trivial projection to \(G\). The result
identifies a difference of adelic traces on \(X^U\) with a trace on \(V^J\)
for every compatible level \(U\) with coordinates \(J\times R\).

## Construction

Write \(b\) for the splitting followed by exchanging factors and
\(\rho=X\circ b^{-1}\) for the action in the order \(H\times G\). Take
\(V=X^{R\times 1}\) in this order, with the action of \(G\) from `awayRep`.
It is smooth by `isSmooth_awayRep`. For any open subgroup \(K\subset G\),
the inclusion of \(V^K\) in \(X^{R\times K}\) proves finite dimensionality
by admissibility of \(X\) pulled back through \(b^{-1}\). This works for all
open subgroups, including those that are not compact.

On the ambient space form
\[
 F=nX(\gamma)-\sum_{q\in G_p/L_p} c(q)X(\iota_p(\dot q)),
 \qquad
 T=\sum_{r\in R/(R\cap yRy^{-1})}\rho(\dot r y,1) F.
\]
Here \(X(\gamma)\) denotes the commuting action, \(\iota_p\) is
`localInclusion`, and \(c\) is the finitely supported scalar extension of
\(f\) from \(\mathbb Q\) to \(\mathbb C\). Both sums use chosen
representatives. Each term in \(F\) commutes with \(G\), by equivariance of
\(X(\gamma)\) or the local projection hypothesis. Each summand in \(T\) then
commutes with \(G\) by the product law.

Let \(P_R\) be `Compact.averageMap` for the restricted \(H\)-action.
`compress_away` gives the equivariant endomorphism \(u=P_R T|_V\).
Naturality of averaging applies to every \(\rho(1,a)\) since that operator
intertwines the \(H\)-action. The projection makes sense on arbitrary
ambient images. Its value on any already \(R\)-fixed image is the image
itself. This construction depends on \(R,y,p,f,\gamma,n\) and the actions
and splitting, and is independent of \(J,U\) and the splitting witness for
\(U\) at \(p\).

## Comparison and normalization

For a compatible \(U\), `splitLocalHeckeAction_coe` followed by
`heckeAct_apply` shows that the above sum defining the local part of \(F\)
is the actual split local action on \(X^U\). Thus \(F\) preserves this
space. For \(v\in V^J\), transport it by `awayFixedEquiv` and the fixed-vector
identification through \(b^{-1}\). Under these identifications \(Tv\) is the
raw double-coset operator at \((y,1)\) applied to \(Fv\). In `realize_away`
the coset sum on the \(J\)-side for the label \(1\) has one term. In
particular \(Tv\) is already fixed by \(R\times J\), so the projection
introduces no index or volume multiplier.

For \(b(g)=(y,x)\), `awayFixedEquiv_heckeOperator` transports \(D_J(x)\)
to the operator at \((1,x)\). By `heckeOperator_prod_eq_right_comp_left`
its composition with the operator at \((y,1)\) gives the operator at
\((y,x)\). The factor order comes from \(b\).
`product_trace` uses `levelHeckeCongr_doubleCoset` and `levelHeckeCongr_smul`
to carry this last operator to \(D_U(g)\). Invariance of trace under the
composite linear equivalence and linearity give
\[
 \operatorname{tr}(D_J(x)u_J)=
 n\operatorname{tr}(D_U(g)X(\gamma))-
 \operatorname{tr}(D_U(g)\,\mathrm{splitLocalHeckeAction}(f)).
\]
`regularCell_trace_of_mem` checks the case \(x\in J\) directly by right
invariance and the identity coset. The left side then equals
\(\operatorname{tr}(u_J)\).

This is an internal operator calculation for the two terms of the comparison
in Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §5, pp. 661–663. The proof uses the
product and level operators, compact averaging, and linear algebra. It
uses no Frobenius bounds, spectral isolation, regularity, or arithmetic
trace comparison. In the right-frame convention the adelic input acts via
\(g\mapsto\operatorname{op}(g^{-1})\). The swap in \(b\) only orders the
auxiliary and away groups. It leaves the physical split factors at \(p\)
unchanged. For geometric Frobenius at \(v_\theta\) and the test at
\(\theta\circ\mathrm{conj}\), the rank-three check of the
[frame conventions](../../../../../notes/harris/cm-frame-frobenius-conventions.md)
therefore keeps the valuations \((1,2)\) at fixed \((w,\bar w)\) for
multiplicities \((2,1)\) at the first power.
