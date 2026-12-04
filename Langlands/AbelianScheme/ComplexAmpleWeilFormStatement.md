# The finite Weil values of an ample line bundle over the complex numbers

`ComplexAmpleWeilFormStatement` asserts that there is one sign `σ`, equal to
`1` or `-1`, with the following property. Let `A` be an abelian scheme over
`Spec ℂ` with its actual exponential `u`, and let `W` be a presentation of its
actual dual. For every ample line bundle `L` on `A`, some positive Riemann form
`R` on the period lattice satisfies
`IsComplexWeilForm P u W σ (lineBundleMumford P A W L) R.integralForm`. That is,
the Weil pairing of `exp(x / n)` with `φ_L(exp(y / n))` equals
`exp(2πi σ / n) ^ R(x, y)` for all periods `x, y` and every positive `n`. Here
`φ_L = lineBundleMumford P A W L` is the Mumford homomorphism `a ↦ t_a^*L ⊗ L^{-1}`
into the actual dual. `ComplexRiemannForm` uses the positivity convention
`R(x, i x) > 0` for `x ≠ 0`.

The sign `σ` is fixed before the abelian scheme, so it is the same for all
complex abelian schemes, presentations, ample bundles and levels. It accounts
for the conventions of the finite Weil pairing, of the exponential generator
and of positivity.

## Source

J. S. Milne, *Abelian Varieties* (1986, author revision 2022), §16,
Example 16.3, printed pp. 30–31 (literature ID
`milne-abelian-varieties-1986-author-2022`). There the Chern class `E^λ` of
`λ ∈ NS(A)` is a skew form on `H_1(A^an, ℤ)`, and it is a nondegenerate Riemann
form exactly when `λ` is ample. Its Weil pairing is
`e^λ_l(a, a') = ζ^{−E^λ(a, a')}` with `ζ = (e^{2πi/l^n})_n`.

The finite formula is in D. Mumford, *Abelian Varieties* (Oxford University Press,
1970), §24, Theorem 1 and the computation after it, printed p. 237 (literature
ID `mumford-abelian-varieties-full-scan`, PDF p. 123). For
`L = L(H, α)` and `E = Im H`, that computation gives
`ē_n(π(u/n), φ_L π(v/n)) = (e^{2πi/n})^{−E(u, v)}` for periods `u, v`.
Positivity of `H` for ample `L` is Mumford's Theorem of Lefschetz in §3, printed
pp. 29–30 (PDF pp. 19–20). Mumford's `H` is positive definite when
`E(i x, x) > 0` for `x ≠ 0`. By the Appell–Humbert theorem in §2, printed p. 20
(PDF p. 15), the analytic line bundle of `L` is some `L(H, α)`. This convention is opposite to that of
`ComplexRiemannForm`, so `R = −E` here, and `σ` absorbs the resulting signs. The
statement is derived from these sources. It identifies the period lattice of the
analytic theory with the kernel of the actual exponential `u`.
