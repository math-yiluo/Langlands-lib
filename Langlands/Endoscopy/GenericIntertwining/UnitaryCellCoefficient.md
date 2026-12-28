# The two grades on a multipliable root and continued Jacquet lines

This module evaluates the multipliable rank-one step in the
nonarchimedean comparison of AGIKMS v3 Theorem 1.8.1, using the special
unitary calculation of §2.7 and the local factors in `MonomialUnitary`.

`UnitaryCell.coefficient` restricts the weak Weyl integral to a
measure-preserving root chart for \(\mathrm{SU}(2,1)\). Testing against
the common smooth inducing functional gives an absolutely convergent
scalar integral on \(E\times E_0\), so Fubini computes the trace-zero
variable first. `UnitaryCell.source` evaluates the ordinary source
integral for positive real part. `UnitaryCell.regular` evaluates the
target with the reflected character \(a\mapsto\chi(\bar a)^{-1}\),
unchanged middle character \(\delta\) and parameter \(-s\). The reflected
character is again unitary. Substitution in the rank-one scalar
identity gives the equation on every ambient section.

`InversionField.UnitaryModels` records the quadratic tower of inversion
fields, self-duality on the trace-zero line, the root chart, the
Jacquet cells and the normalized Borel weights. It specifies the two
grades through the inducing character \(\chi/BC(\delta)\) and
\(\chi|_{F^\times}\eta_{E/F}\), with the opposite additive character
in `unitaryGrades`. The scaled parameter satisfies
\(0<\Re s<1/2\).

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

`unitary_models_coefficient` chooses a shift detected by the trace
character and applies `unitary_coefficient` with these grades. It
proves \(C_a(t)\Omega^w_z(J_z f)=\Omega_z(f)\) under the model
hypotheses, weak Weyl realization and Jacquet continuation with flat
extensions on an unramified line. The statement does not construct
the root datum or the line from an arbitrary parabolic.
