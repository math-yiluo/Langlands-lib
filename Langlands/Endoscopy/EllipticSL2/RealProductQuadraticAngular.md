# Continuous real χ-data and odd angular powers

Let \(e\) be a nonsquare in \(\mathbb R\). Write \(E=\mathbb R(\sqrt e)\)
and use the coordinate \(z:E\simeq\mathbb C\) given by `complexCoordinates`.
For a continuous character \(\eta:E^\times\to\mathbb C^\times\),
`isChi_iff_oddAngular` proves
\[
 \eta|_{\mathbb R^\times}=\operatorname{sgn}
 \quad\Longleftrightarrow\quad
 \exists!\,m\in\mathbb Z,\quad
 \eta(y)=\left(\frac{z(y)}{|z(y)|}\right)^{2m-1}
 \quad\text{for all }y\in E^\times .
\]

`angularLift` sends a point of the unit circle to its preimage in
\(E^\times\). Applying `realChi` recovers that circle point as a complex
unit. Hence `ProductGlobalization.Cartan.zpow_separate` distinguishes the
weights on these lifts, proving `oddAngular_injective`.

In the forward direction, express \(\eta\) in complex coordinates and apply
`HarmonicAnalysis.exists_zpow_of_continuous_circle_mul` to its restriction
to the circle. At \(-1\) the value is \(-1\), so the exponent is odd.
Every \(y\) is the product of the lift of \(z(y)/|z(y)|\) and the positive
scalar \(|z(y)|\), where the character is trivial. This proves the formula
on all units. The converse is `oddAngular_isChi`.

## Simultaneous realization

Let \(K\) be a number field, \(d\) a nonsquare in \(K\), and
\(L=K(\sqrt d)\). Let \(r\) index distinct real places of \(K\) at
which \(d\) is nonsquare. Prescribe a continuous character \(\eta_i\)
satisfying `IsChi` at each such place, with the local coordinates above.

If \(L\) is CM, `exists_quadraticChiRealization` gives one Hecke character
\(\xi\) of \(L\) whose oriented components `quadraticReal` are exactly
the \(\eta_i\). It satisfies \(\xi(c(x))=\xi(x)^{-1}\) for CM conjugation
\(c\) and is unramified on a prescribed finite set \(P\) of finite places
of \(L\) disjoint from \(c(P)\). The proof chooses the unique integer at
each place and applies `exists_quadraticWeightRealization` simultaneously.

Suppose \(K\) is totally real, the index type is finite and \(r\) is
surjective. Then `quadraticCM` supplies the CM hypothesis. With
\(P=\varnothing\), `exists_quadraticChi_finite` obtains a single
\(\xi\) realizing the prescribed family and satisfying, for every
\(y\in L^\times\),
\[
  F_\xi(y)\prod_i \eta_i(y_i)=1,\qquad
  F_\xi(y)^2=\prod_i \eta_i\big((\operatorname{hilbertMap}(y))_i\big)^{-1}.
\]
Here \(F_\xi\) is the product of the finite components of \(\xi\)
and subscripts \(i\) denote the corresponding real projections.
The proof rewrites the finite product by `quadraticComplement_eq_finite`
and uses `quadratic_product` and `quadraticComplement_sq`. Uniqueness
concerns the local exponents. No uniqueness of the global character is
asserted.
