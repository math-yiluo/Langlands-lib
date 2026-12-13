# Weighted decay on affine rays

`projectedSplitExp` is the projection of the split exponential to
\({}^0G\) along the central split component. For an inner-type group, a
minimal parabolic pair, and a continuous centre-finite, compact-bifinite
function with a unitary split-central character,
`tendsto_exp_mul_norm_coefficient` proves that membership of the restriction
to \({}^0G\) in \(L^p\), for real \(p\ge 1\), implies
\[
 e^{2t\rho(H)/p}|f(k\exp(X+tH)l)|\longrightarrow 0
 \quad(t\to+\infty)
\]
for every \(H\) with \(\rho(H)>0\), every split offset \(X\), and fixed
\(k,l\in G\). Every noncentral direction of the closed positive chamber has
positive \(\rho\) by `rho_apply` and positivity of the multiplicity of a
root which is positive on the direction.

The proof uses `integral_nilradicalConj_splitPartExp` and the compact
Haar overlap estimate. Conjugation on the nilradical by the projected
exponential agrees with the action of the original exponential, since the
projection is a homomorphism fixing the nilradical. The inverse modulus
factor is \(e^{-2\rho}\), so the overlap volumes multiplied by \(e^{2\rho}\)
are bounded on each compact set. Applying
`tendsto_haarDoubleIntegral_of_overlap` to the integrable norm power and
using `exists_coefficient_haarDoubleIntegral_bound` gives the weighted
limit on the zero group. The unitary character preserves the norm under
projection. Taking the positive \(p\)-th root and absorbing the fixed offset
into the left multiplier gives the asserted formula.
