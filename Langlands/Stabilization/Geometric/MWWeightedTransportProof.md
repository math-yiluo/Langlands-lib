# Change of variables for weighted orbital integrals and their limits

`Langlands.Stabilization.mwWeightedTransport` proves
[`MWWeightedTransportStatement`](MWWeightedTransport.md). The construction
keeps the unit data, the ambient and auxiliary conditions, the class
bijections and the transfer factor equations of `IntegralTransport`.
It obtains the two functions of `WeightedTransport` from the given rows.

## One quotient integral

Let \(R\) have element \(\gamma\) and subgroup \(H\). If \(y\) is the
representative chosen by `Quotient.out` for \(Hx\), then
\(h=yx^{-1}\in H\) by the quotient relation. Since \(h\) commutes with
\(\gamma\), `orbit_proj` gives
\[
  y^{-1}\gamma y=x^{-1}h^{-1}\gamma h x=x^{-1}\gamma x.
\]
For a transport from \(R\) to \(R'\) along \(a\), the quotient equivalence
\(e\) takes \(Hx\) to \(H'a(x)\), and the target element is \(a(\gamma)\).
Taking \(x\) to be the chosen representative of \(q\), `orbit_transport`
therefore gives \(\operatorname{orbit}_{R'}(e q)=a(\operatorname{orbit}_R(q))\).

The weight at \(e q\) equals the weight at \(q\) in the first row. Hence
pulling the second integrand back by \(e\) gives the first integrand for
\(f\circ a\). In `change`, `MeasurePreserving.integral_comp'` applies to
this measurable equivalence with the supplied quotient measures. The
discriminants agree, so multiplying by their common square root gives
\[
  R'.\mathrm{value}(f)=R.\mathrm{value}(f\circ a).
\]

## Finite sums, limits and class indices

At each parameter the two rows for each index have the same coefficient.
`limit_change` sums the row equalities and applies `limUnder` to equal
functions of the parameter. This proves the identity on arbitrary tests
with Lean's total definitions of the integral and `limUnder`. It requires
no exchange of summation and limit and gives no convergence assertion
for arbitrary tests. On each prescribed unit test, `Evaluates` supplies
integrability and convergence. `at_unit` uses the convergence clause and
the nontriviality of the filter to identify `limUnder` with the specified
weighted value.

For each pair \(r\), the families are indexed by classes of the second
expansion. Thus \(J_r(i,f)\) uses the left rows at \(\tau_r^{-1}i\), and
\(J'_r(k,f)\) uses the right rows at \(k\), both on the product test
\(x\mapsto\prod_v f_v(x_v)\). The first unit evaluation uses
\(\tau_r(\tau_r^{-1}i)=i\), and the second applies directly. For the
pullback, \(\tau_r^{-1}(\tau_r k)=k\) puts both functions in the same
family. Composing the product test with `tupleAction` gives the product
of the local pullbacks by definition. Thus `limit_change` yields
\[
  J'_r(k,f)=J_r\bigl(\tau_r k,(f_v\circ a_v)_v\bigr),
\]
where \(a_v\) is the action of the specified local adjoint point.
The equalities of unit data and bijections and the two heterogeneous
equalities identifying the functions all hold by reflexivity.
