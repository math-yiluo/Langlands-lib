# Adjacent normalization from heights and adjoints

`PadicAdjacentRegularityStatement` is a sufficient condition for the adjacent
normalization used by `PadicAdjacentAxisStatement`. It isolates a step in
the imaginary-axis regularity needed for AGIKMS v3 §1.7, Proposition 1.7.2
and its proof in §A.6. The formulation with height walls and compact-picture
tests is derived from `HeightWallAdjoint` and the frame normalizing factors.

Let the standard parabolics be indexed by `std`. Fix a closed Levi subgroup
\(M\), a smooth complex representation \(\rho\) of \(M\), a height homomorphism
\(H:M\to\mathbb Z^\iota\) with open kernel, and the twists given by
`unramifiedTwist ρ H q`. For each chamber in `parabolicsWithLevi std M`,
assume `HeightData` for a common compact open subgroup \(K\). Assume a
meromorphic same-Levi family realizing the integrals for the given measures.
The normalizers \(r_s(P,Q)\) use the specified frame, Levi datum, block
characters, continuous Weil–Deligne pairs and local-factor conventions.

## Geometry of an adjacent pair

Distance one means that the set of separating Levi subgroups is a singleton
\(\{T\}\). For an ordered pair \((P,Q)\) of this kind,
`ArthurNormalization.AdjacentHeightWalls` requires a nonzero continuous complex
linear form \(b\) on the parameter space. For each \(\delta\in\ker b\),
the source Iwasawa heights on the target radical pair trivially with
\(\delta\). Also, for every weight \(\beta\) of either
\(P\cap T\) or \(Q\cap T\) selected by `leviWeights`,
\[
  \sum_i \delta_i\,\beta(\mathrm{wt}_i)=0.
\]
The latter condition makes each exponent constant on the fibres of \(b\).
The statement assumes this geometry only when \(\iota\) has two distinct
indices. For a single index, evaluation at that index has zero kernel.

## Analytic inputs and conclusion

`SameLeviFamily.AdjacentLineTests` requires, for each ordered adjacent pair,
\[
  J_s(Q,P) J_s(P,Q)=r_s(Q,P)r_s(P,Q)\,\mathrm{id}
\]
on a dense open set. If there is at least one index, fix an imaginary base
point \(t\). For a dense set of real directions \(a\), use the flat pictures
on the complex line \(t+za\). In two complex inner product spaces, fixed for
this pair and base point, require linear maps from the two spaces of sections
at \(t\), with the target map injective. The maps may depend on the direction.
At a set of nonzero \(z\) accumulating at zero, the two scalar norms must
agree and the two operators must be adjoint in the sense of
`CompactTesting.AdjointTests`.

The conclusion `SameLeviFamily.AdjacentNormalization` retains the dense open
identity and gives a holomorphic representative of each normalized entry
at every imaginary parameter, agreeing with the quotient on an open set
whose closure contains a neighborhood of that parameter. When there are no
indices the parameter space is a point and the line tests are unnecessary.
The comparison, the required adjointness and the higher-dimensional geometry
are hypotheses of this criterion.
