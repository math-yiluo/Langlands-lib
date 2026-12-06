# Block cuspidality of the global metaplectic induced functions

`Langlands.Covering.GenuineAutomorphic.metaplecticInducedFunctionsCuspidal` proves
`MetaplecticInducedFunctionsCuspidalStatement` at universes `u` and `v`. If every
block space \(V_i\) is contained in the cuspidal function space for its lift
family, then every induced function \(\Phi\) is cuspidal along the standard
maximal block parabolic subgroups of each factor of the Levi.

Fix a block \(i\) and a point \(y\) of the covered Levi. Membership in the
induced space puts the pullback of \(h\mapsto\Phi(hy)\) along the ordered block
product in the span of the product functions on \(\prod_j H_j\). Evaluating a
product function on the tuple with \(x\in H_i\) in slot \(i\) and identities
elsewhere gives its \(i\)-th factor times the product of the other factors'
values at the identity. This evaluation is linear, so it sends the entire span
into the restriction of \(V_i\) to \(H_i\). The ordered product of this tuple is
\(x\) in the covered Levi. Consequently there is one \(\varphi\in V_i\) with
\(\Phi(xy)=\varphi(x)\) for every \(x\in H_i\).

For a fixed \(m\), the function \(\psi(x)=\Phi(xm)\) on the full block cover is
continuous by continuity of \(\Phi\) and multiplication. To check rational
invariance at \(x\), use the preceding restriction with \(y=xm\). A lifted
rational point belongs to \(H_i\), and \(\varphi\) takes the same value there and
at the identity. For a constant term at \(x\), use the same choice \(y=xm\).
The matrix under each unipotent lift has determinant one by
`Langlands.GeneralLinear.determinant_blockUnipotent`, so the lift belongs to
\(H_i\). The integrand for \(\psi\) at \(x\) thus equals the integrand for
\(\varphi\) at the identity pointwise on the quotient of adelic matrices by
rational matrices. The two constant terms agree, and the latter vanishes by
cuspidality of \(\varphi\).

This is the single-block case of the constant-term computation in S. Takeda,
“Remarks on metaplectic tensor products for covers of \(\mathrm{GL}_r\),”
*Pacific J. Math.* 290 (2017), 199–230, Proposition 3.14 and its proof on printed
p. 214 (PDF p. 17), following the scalar realization (3.13).
[Published article](https://msp.org/pjm/2017/290-1/pjm-v290-n1-p07-p.pdf).
The retained source is `takeda-2017-remarks-metaplectic-tensor-products` with
SHA-256 `c341bcdeca3f89f6a18fe2641ce9dc81e9fa8961e8422a41909a2b006948a246`.
