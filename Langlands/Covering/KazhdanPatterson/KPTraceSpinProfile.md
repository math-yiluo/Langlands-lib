# From triangular integrals to the principal spin test

Let \(f\) and \(g\) be continuous compactly supported functions on
\(\mathrm{GL}_2(\mathbb R)\), biinvariant under the orthogonal group.
Write \(\Delta(a,b,w)\) for `triangle a b w`, whose upper entry is
\(\sqrt{|ab|}\,w\), and \(H\) for `spinHalfAngle`.
Suppose for every \(a,b>0\) that
\[
 \int_{\mathbb R} H(\Delta(a^2,b^2,w))\, g(\Delta(a^2,b^2,w))\,dw
 =\int_{\mathbb R} f(\Delta(a,b,u))\,du .
\]
Then `spinHalfAngle_eq_halfTransfer_of_triangle` gives
\(H(x)g(x)=\operatorname{halfTransfer}(f,x)\) at every \(x\) with
positive determinant and normalized trace greater than \(-2\).

To see how the spin coefficient enters the comparison, write \(L\) for
`lengthParam` and \(T\) for `realTrace`. The argument of the ordinary
radial profile of \(g\) is \(L^2-4\). The coefficient \(H\) equals the
half-angle weight \(\sqrt{L+T}/(2L)\) times \(\sqrt{2L}\). This motivates
`spinProfile`, which at logarithmic scale \(c\) and argument \(t\)
is
\[
 \sqrt{2(t+2)}\,\operatorname{profile}(g,2c,(t+2)^2-4).
\]
Substitution at \(t=L-2\) gives `spinHalfAngle_smul_eq_halfProfile`.

Both the ordinary and adjusted profiles are continuous and vanish for
large positive arguments, by the bound on the upper entry over compact
support. At fixed \(c\), any split trace \(T\ge 2\) is obtained by taking
\(a,b=\exp(c\pm\operatorname{gapInv}(T-2)/2)\). The assumed integral
equality is then exactly the hypothesis of `eqOn_of_halfProfile_split`
in `KPTraceProfileAbel`. It identifies the adjusted profile of \(g\) with
the ordinary profile of \(f\) on the nonnegative half-line. Finally,
\(L-2\ge 0\) gives the claimed pointwise equality.
