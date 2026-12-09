# The root-power element and the canonical power coroot

Assume the local Steinberg kernel maps send coroot defects to the inverse
Kazhdan–Patterson symbols. Let \(L(a)\) be the canonical adelic coroot lift
for a root \((i,j)\), with \(i\ne j\), and let \(z\) be any lift of the
diagonal matrix with entry \(-1\) at \(i\) and \(1\) elsewhere.
`KPAdelicPowerLiftComparisonStatement` identifies
\(L(a)^n[L(a),z]^{n(n-1)/2}\) with \(L(a^n)\) in the inducing subgroup.

Writing \(B\) for the arithmetic idelic Hilbert pairing, induction on \(m\)
in the coroot defect formula gives
\[
L(a)^m=\iota\bigl(B(a,a)^{\binom m2}\bigr)L(a^m).
\]
Conjugation by \(z\) negates the parameters of both transvections in the
rank-one Weyl word \(W(a)\). The canonical transvection lifts inherit this
identity from their projections because each is an \(n\)-th power of a lift
and the central kernel has exponent dividing \(n\). Since \(L(a)=W(a)W(-1)\)
and \(W(1)W(-1)=1\), this gives \(zL(a)z^{-1}L(-1)=L(-a)\).
The defect formula then gives \([L(a),z]=\iota(B(a,-1))\).
Bimultiplicativity and the Steinberg relation \(B(a,-a)=1\) cancel the
two central factors.

`kpEisensteinTwist_powerCoroot_eq_one_of_divisor` applies this equality
to the inducing character. Its twist on \(L(a^n)\) is the corresponding
root Hecke character at \(a\) multiplied by the power of the idelic norm
in the divisor condition. The condition makes that product one.
