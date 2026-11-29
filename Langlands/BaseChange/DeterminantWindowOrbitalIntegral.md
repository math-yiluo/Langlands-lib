# The determinant window and the ordinary orbital integral

`DeterminantWindowOrbitalIntegralStatement` compares an integral on `G = GL_n(F)` to
an orbital integral over `H \ G`, where `n > 0`, `F` is a nonarchimedean local field
and `H = glCentralizer γ` for an element `γ ∈ G`. The measures are a group measure
`μ`, a right-invariant Haar measure `μγ` on `H`, and a quotient measure `νγ` compatible
with `μ` and `μγ` in the sense of `QuotientIntegration.IsCompatible`.

Write `d(g)` for the normalized order of `det g` and let `b` be the indicator of
`0 ≤ d(g) < n`. `determinantWindow_self_apply` identifies `b` with the determinant
window over the base field, using `Algebra.norm_self`. For any continuous complex
function `f` for which `k(x) = b(x) f(x⁻¹ γ x)` has compact support, the statement
identifies the `μ`-integral of `k` with the `νγ`-orbital integral of `f` multiplied by
`μγ.real {h ∈ H | 0 ≤ d(h) < n}`. Here `μγ.real` is Mathlib's real-valued measure.
The equality implies that a nonzero integral of `k` gives a nonzero orbital integral
for the supplied compatible measures.

`determinantWindowOrbitalIntegral` proves the comparison by the Weil integral formula
in `QuotientIntegration.IsCompatible`. In the inner integral at the coset `Hx`,
`f((hx)⁻¹ γ (hx))` is independent of `h`. The indicator requires `d(h)` to lie
in `[-d(x), n - d(x))` because `detOrd_mul` gives `d(hx) = d(h) + d(x)`.
All windows of this length have equal `μγ`-measure by
`measure_inter_degreeWindow_eq` applied to the whole centralizer. Its group element is
the scalar uniformizer, which belongs to `H` and has determinant order `n`.
Factoring the resulting constant out of the quotient integral gives the formula.
