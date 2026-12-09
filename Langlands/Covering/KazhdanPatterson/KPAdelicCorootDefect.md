# The multiplicative defect of the adelic coroot lift

Assume at each place that the local Steinberg kernel map sends each
coroot defect at \(a_v,b_v\) to the inverse Kazhdan–Patterson symbol
at \(a_v,b_v\). The canonical coroot word gives a lift \(L(a)\) of the
coroot at an idèle \(a\). Under this hypothesis, `kpAdelicCorootLift_mul`
computes the defect of this word as
\[
L(a)L(b)=\iota\bigl((a,b)_{\mathrm{arith}}\bigr)L(ab),
\]
where \(\iota\) is the central inclusion and \((a,b)_{\mathrm{arith}}\) is the
arithmetic idelic Hilbert pairing.

The restricted representatives of \(L(a)\), \(L(b)\), and \(L(ab)\) are
the canonical local coroot words. The Steinberg defect formula for the
level-normalized local cover gives the inverse of the Kazhdan–Patterson
pairing, which is the arithmetic local symbol. The adelic cover map
multiplies the coefficients of a central family, giving the product of those
local symbols.

`KPCorootPrincipalTranslationStatement` assumes the same compatibility.
Let \(\sigma\) be a homomorphic splitting of the rational embedding of
\(\mathrm{GL}_r(K)\). The formula applies to a genuine function \(f\) with
central character \(\varepsilon\) that is left invariant under the restriction
of \(\sigma\) to rational diagonals. For a principal idèle \(b\),
`kpAdelicCorootLift_rational` identifies \(L(b)\) with the split lift of the
rational coroot. Consequently \(f(L(b)L(a)g)=f(L(a)g)\). Substituting
the defect formula and using skew-symmetry of the pairing gives
\[
f(L(ba)g)=\varepsilon\bigl((a,b)_{\mathrm{arith}}\bigr)f(L(a)g).
\]
