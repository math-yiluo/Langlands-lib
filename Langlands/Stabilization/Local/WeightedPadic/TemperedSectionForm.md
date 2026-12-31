# A common invariant positive form on sections

`TemperedInduction.common_form` starts with a positive form $b$ for the
inducing representation preserved by its twisting operator. For a section
vector $v$ let $v_\nu=R(\nu)v$. The pairing
$\varphi_{v,w}(x)=b(v_\nu(x),w_\nu(x))$ is locally constant. Integrate it
against the indicator of $JK$, with $J$ a compact open subgroup and $K$ the
compact subgroup of the chart. This set is compact, open, right invariant
under $K$ and contains the identity. Thus the integrands are continuous
with compact support, and the form is Hermitian and positive semidefinite.

Let $B$ be the action at the twisted origin. Ordinary section covariance
makes $\varphi_{v,w}$ transform by the square of the ratio of chart roots.
The twisted action formula for $\rho(d)B$ makes
$\varphi_{\rho(d)Bv,\rho(d)Bw}$ transform in the twisted coordinates of
`compare_integrals` by the square of the chart root. The unitary character
and imaginary phase have modulus one, and both inducing operators preserve
$b$. Hence `compare_integrals` proves invariance under $\rho(d)B$. Taking
$d=1$ gives invariance under $B$, and using surjectivity of $B$ gives
invariance under every $\rho(d)$.

If $v_\nu(d)$ is nonzero, the translate by $d$ has nonzero value at the
identity. Its diagonal integrand has strictly positive real part there and
therefore on an open set of positive Haar measure. The diagonal integral
is then positive by nonnegativity elsewhere. Invariance and injectivity of
$R(\nu)$ now give definiteness.
