# One depth for the full weighted equation

Fix lower local data \(L\), a regular parameter \(b\), and a representative
\(X\) of its toral orbit. `RootInduction.LocalData.DiagramDepth` imposes
three conditions on \(n\).

* `LeviJetDepth` separates all ambient roots from zero and detects the
  Levi discriminant at quotient order \(|W_S|^2 n\).
* `NearbyDepth` holds at the ordinary projection of \(b\) with vector \(X\).
* It also holds at every induced parameter with the restricted vector.

`eventually_diagramDepth` proves these conditions for every sufficiently
large \(n\). Each family has such a bound by `exists_nearbyDepth` and
monotonicity in the lower bound. There are finitely many induced rows,
so the intersection of their eventual conditions is eventual.

Take a scalar diagram \(R\) over an unramified stage of degree congruent
to one modulo the order of the unramified quotient group. Let \(b_0\)
denote the canonical lift and let \(Y\) represent another upper parameter
\(b'\). Suppose `ToralMatch` holds for \(X,Y\) at a diagram depth and the
lower valuation is zero on the divisors of the ambient Weyl order.
`ScalarDiagram.equation_iff_of_match` proves
\[
 R.\mathrm{data}.\mathrm{Equation}(b_0)
 \quad\Longleftrightarrow\quad
 R.\mathrm{data}.\mathrm{Equation}(b').
\]
The ordinary term agrees by `nearby_character_eq`. For a row \(i\), the
restriction preserves toral matching and the row's Weyl order divides
the ambient one by `weyl_dvd`. Thus `NearbyDepth.trivial_eq` gives equality
at that row. The resulting equality of functions on the row set preserves
the entire stable expansion and its fixed coefficients.

For integral parameters, `equation_iff_of_parameterJet` also gives this
equivalence from congruence of the Levi invariants at order \(|W_S|^2 n\)
after identification of the closures. It uses `ParameterJet.existsUnique_match`
to obtain the matching vector. A finite coefficient field and invertibility
of the Weyl order give the required valuation condition by `weyl_orders`.
