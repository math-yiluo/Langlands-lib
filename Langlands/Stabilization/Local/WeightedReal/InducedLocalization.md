# The height character in the common compact picture

This is a derived criterion for the projected cutoff and extension in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.1.2, pp. 468–471 and Waldspurger, *La formule des traces locale
tordue*, §§1.2 and 6.4. It uses the rapid bounds on values supplied by
`WeightedDecayStatement` under its hypotheses.

## The distribution

`HasHeightCharacter` records the following properties of a family of linear
forms \(J_v\) on compact smooth tests. The height variable \(X\) runs over
a real Euclidean space \(A\), with Euclidean volume in both \(X\) and \(v\),
so the imaginary spectral coordinate is \(2\pi i v\). For every test \(f\),
\(j_f(v)=J_v(f)\) is integrable, and

\[
 F_f(X)=\int_A e^{-2\pi i\langle v,X\rangle}j_f(v)\,dv
\]

is smooth in \(X\) and continuous in \(f\) at fixed \(X\). For every
integrable \(b\) on \(A\), use the positive sign in \(\widehat b\)
(`heightHat`). The two absolutely convergent pairings are

\[
 \int F_f(X)b(X)\,dX=\int j_f(v)\widehat b(-v)\,dv,\qquad
 \int F_f(X)\overline{b(X)}\,dX=\int j_f(v)\overline{\widehat b(v)}\,dv.
\]

The first uses the bilinear convention of V.1.2 and the second the
sesquilinear convention in §6.4.

Given heights \(H'\) on the test manifold and \(p'\) on \(A\) with common
target \(B\), multiplication of a test by \(b\circ H'\) for smooth \(b\)
on \(B\) multiplies its coefficient by \(b\circ p'\). The image under \(p'\)
of the closed support of \(F_f\) is contained in \(H'(\operatorname{supp} f)\).
At fixed \(X\) there is a unique continuous linear extension \(L_X\) to
almost compact tests for \(H'\). For such a test \(g\), \(L_X(g)\) varies
smoothly with \(X\), and for compact smooth \(b\) on \(B\) one has
\(F_{(b\circ H')g}(X)=b(p'X)L_X(g)\). Continuity uses `testTopology`
and `almostCompactTopology` respectively.

## Criterion for normalized induction

`InducedLocalizationStatement` takes the compact picture of `commonInduction`
at exponent \(\nu(v)\), a fixed bounded operator \(T\) on that space and a
left Haar measure. Take \(H'=H+o\), \(p'=p+o\), with smooth additive group
height \(H\) vanishing on the zero group, linear \(p\) and common origin \(o\).
In the split exponential coordinates of the parabolic pair require
\(p(Y(t))=H(\exp t)\) and
\(\nu(v+u)(t)-\nu(v)(t)=2\pi i\langle u,Y(t)\rangle\).

Assume that \(W_v\) has graph given exactly by the component equations
\(\ell_i z=M_i(x_0+x(v))\ell_i y\) for input \(y\) and output \(z\).
Here \(M_i\) is `continuedWeight` for the given root subset, scalar factors
and unitary chamber maps, with rank-one transitions and one fixed chamber
map per component. The parameter map \(x\) is real linear, and for each
root \(\alpha\) its restriction coordinate is
\(x(u)(\alpha|_a)=\langle u,q(\alpha)\rangle\) with \(p(q(\alpha))=0\).

Suppose \(W_v\pi_{\nu(v)}(f)T\) is everywhere defined and trace class with
trace \(J_v(f)\), where the linear forms are separately continuous in test
and frequency and decrease faster than every inverse power in frequency for
fixed test. Then `SpectralModulation` and `HasHeightCharacter` hold. The
fixed operator can in particular be the twist in `CommonTwistStatement`.
The graph description allows comparison directly in the common Hilbert
space. The criterion assumes the trace and decay hypotheses and imposes
no spectral derivative estimates.
