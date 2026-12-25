# Proof of full orbital matching in Levi product coordinates

`fullOrbitMatching` proves `FullOrbitMatchingStatement`. The proof
applies `fullOrbitSum` (the proof of `FullOrbitSumStatement`) twice at
each matching parameter \(\xi\), once on each side, and then compares
the two covering-degree formulas through the integer relation
\(q_\xi t = p_\xi s\), where \(s=\mathrm{idx}\) and \(t=\prod_i t_i\).

## The two applications of the full orbital sum

On the source side the embedding is
\(e_0 = \iota_N\circ\beta\circ\alpha^{-1} : \prod_i H_i \to M\), where
\(\iota_N\) is the inclusion of the open subgroup \(N\). The source
cover \(\mathrm{RationalProductCover}(O, S_\xi, e_0, \gamma_\xi, w_\xi,
p_\xi)\) and \(p_\xi>0\) give, by `fullOrbitSum`, a distribution
\(A_\xi\) on \(M\) with \(A_\xi(f) = S_\xi(f)\) for every test \(f\),
with \(A_\xi(f)=A_\xi(f')\) whenever \(f\) and \(f'\) agree on the image
of \(e_0\), and with
\[
 p_\xi\,A_\xi(f) = B_\xi\bigl(O(h)\bigr)
 \quad\text{whenever } f(e_0(x)) = h(x) \text{ for all } x .
\]
Here \(B_\xi\) is `orbitAverage` for the common parameter list
\(\gamma_\xi\) and coefficients \(w_\xi\), and \(O(h)\) is the function
\(y\mapsto\) `O.productSum y h` of the stable parameter.

On the target side the target cover with degree \(q_\xi>0\) gives, in
the same way, a distribution \(D_\xi\) on \(\prod_i Y_i\) with
\(D_\xi(g) = T_\xi(g)\) and
\[
 q_\xi\,D_\xi(g') = B_\xi\bigl(E(g)\bigr)
 \quad\text{whenever } g'(e(z)) = g(z) \text{ for all } z .
\]
The same functional \(B_\xi\) occurs on both sides because the two
covers share the parameter list and the coefficients.

## Restriction of the extended tests

For a test \(f\) on \(\prod_i H_i\), the source extension
\(\mathrm{src}(f)\) is `cosetTest` at the identity of the zero extension
from \(N\) of the pullback of \(f\) along \(\alpha\) and \(\beta^{-1}\).
By `cosetTest_val` its value at \(e_0(x)\) is the value of the zero
extension at \(\beta(\alpha^{-1}x)\in N\), which by
`SchwartzBruhat.extendZero_apply_subtype` is
\(f(\alpha(\beta^{-1}(\beta(\alpha^{-1}x)))) = f(x)\).
So \(\mathrm{src}(f)(e_0(x)) = f(x)\) for every \(x\).

For a test \(g\) on \(\prod_i Z_i\), the hypothesis
\(e(z)_i = \zeta_i(z_i)\) identifies \(e(z)\) with the value at \(z\) of
`productOpenChart U ζ`, the homeomorphism of \(\prod_i Z_i\) onto the
open box \(\prod_i U_i\). The target extension \(\mathrm{tgt}(g)\) is
the zero extension from that box of the pullback of \(g\) along the
inverse chart, so `SchwartzBruhat.extendZero_apply_subtype` gives
\(\mathrm{tgt}(g)(e(z)) = g(z)\) for every \(z\).

## Scaling

Since every \(t_i>0\), the product \(t\) is a nonzero complex number,
so \(u = s/t\) satisfies \(u t = s\). Multiplying the degree relation
\(q_\xi t = p_\xi s\) by \(t^{-1}\) gives \(p_\xi u = q_\xi\).

Put \(\Lambda_\xi = q_\xi^{-1} B_\xi\). The source formula applied to
\(\mathrm{src}(f)\) and \(f\) gives
\(p_\xi A_\xi(\mathrm{src}(f)) = B_\xi(O(f)) = p_\xi u\,\Lambda_\xi(O(f))\);
cancelling \(p_\xi\neq 0\) gives
\(A_\xi(\mathrm{src}(f)) = u\,\Lambda_\xi(O(f))\). The target formula
applied to \(\mathrm{tgt}(g)\) and \(g\) gives
\(q_\xi D_\xi(\mathrm{tgt}(g)) = B_\xi(E(g))\), hence
\(D_\xi(\mathrm{tgt}(g)) = \Lambda_\xi(E(g))\) after cancelling
\(q_\xi\neq 0\).

## The remaining assertions

The support assertion of the statement asks that \(A_\xi(f)=A_\xi(f')\)
when \(f\) and \(f'\) agree on \(N\). Since \(e_0\) takes values in
\(N\), such tests agree on the image of \(e_0\), and the support
property of `fullOrbitSum` applies.

Finally, if \(O(f) = E(g)\) as functions of the stable parameter, then
by linearity of \(D_\xi\)
\[
 S_\xi(\mathrm{src}(f)) = A_\xi(\mathrm{src}(f)) = u\,\Lambda_\xi(O(f))
 = u\,\Lambda_\xi(E(g)) = u\,D_\xi(\mathrm{tgt}(g))
 = D_\xi(u\,\mathrm{tgt}(g)) = T_\xi(u\,\mathrm{tgt}(g)) .
\]

The Lean proof uses `choose` to obtain the families
\(A_\xi, D_\xi\) from `fullOrbitSum` and supplies the existential
witnesses \(A, D, \Lambda\) of the statement.
