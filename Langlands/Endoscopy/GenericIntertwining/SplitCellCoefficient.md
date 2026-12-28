# A split local coefficient on continued Jacquet lines

This module derives the scalar equation for a split rank-one step of
the reduction in AGIKMS v3 §§2.1–2.3. It combines the pinned split
calculation in `RankOneRestriction` with the Jacquet continuation in
`SplitCellTest`. The coefficient uses the trace character on the
inversion field, the prescribed self-dual measure, the opposite
character in the monomial grade and the multiple of the step parameter.

The coefficient uses a reciprocity family \(e\) and an assignment of
local constants \(\varepsilon\) satisfying the separate hypothesis
`IsSystem k e ε`. With \(s=a.\mathrm{multiple}\,t\), the normalization is

\[
 C_a(t)=\lambda(w,\overline{\psi})^{-1}
     \prod_{g\in a.\mathrm{grades}} g.\mathrm{eval}(s).
\]

The inverse Weyl constant uses `InversionField.conjugate`, formed with
the opposite character and the corresponding self-dual measures on the
ground and inversion fields. Each gamma grade also uses the opposite
character. This is the choice of (S1′) in AGIKMS v3, revised §2.6, at
the Shahidi lift. Formula (S2′) would keep these grades and replace
only the inverse Weyl constant by \(\lambda(w,\psi)^{-1}\). The rank-one
calculation proves the (S1′) specialization under the indicated inputs.
The functional \(\Omega\) is the one in §1.8, p. 27, while the operator
\(J\) uses §1.7, pp. 24–25.

`SplitModels` requires a single split root, the indicated grade for a
unitary field character \(\eta\), the strip \(0<\Re s<1\), and a
measure-preserving rank-one chart for the Weyl quotient. The same
homomorphism must give both Jacquet cells and both normalized Borel
weights, respectively \((\eta,s)\) and \((\eta^{-1},-s)\). The two
inducing functionals agree with a common smooth dual vector at the
parameter in question. These are restrictions on the two models.

`RankOneChart.source_integrable` tests the absolutely convergent weak
Weyl integral at the identity. The Shahidi representative and the
Jacquet chart differ by \(m(-1)\). Multiplying the restricted
integrand by \(\eta(-1)\) cancels that discrepancy because its square
is one. Multiplication by the unitary character preserves integrability.

For the source, `SplitCell.sourceValue` computes a compact difference
and uses the translation formula for the absolutely convergent
rank-one integral. The character of the chosen shift differs from one,
so cancellation identifies the integral with the continued source
value. On the target the compact difference itself suffices. The
unramified family there is the pullback along the inverse Levi
isomorphism. `split_models_coefficient` now applies `split_restriction`
to prove

\[
 C_a(t)\,\Omega^w_z(J_z f)=\Omega_z(f)
\]

for every section. The Weyl integral must realize \(J_z\), the two
Jacquet continuations must exist, and flat extensions are required on
both sides. The evaluation point only has to lie in the continuation
domain as far as those Jacquet families are concerned.
