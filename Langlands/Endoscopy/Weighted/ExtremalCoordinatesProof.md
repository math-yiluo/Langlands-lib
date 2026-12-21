# Extremal vectors and the logarithmic coordinates of modified heights: proofs

The module `Langlands.Endoscopy.Weighted.ExtremalCoordinatesProof` proves two of
the three clauses of [`ExtremalHeightsStatement`](ExtremalHeights.md):

* `Unramified.symmetricPower : SymmetricPowerStatement`;
* `Unramified.extremalCoordinates : ExtremalCoordinatesStatement`.

`extremalCoordinates_of` derives `ExtremalCoordinatesStatement` from
`RepresentationStatement` and `NormStatement` of
[`TorusCancellation`](TorusCancellation.md). `extremalCoordinates` applies it to
the proofs `TorusCancellation.laurentRepresentation` and
`TorusCancellation.polynomialNorm` in `TorusCancellationProof`. The argument is
the calculation outlined on the page of the statement: Arthur, *The local
behaviour of weighted orbital integrals*, (3.1)–(3.9), pp. 236–239, in the
symmetric root convention of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.5, pp. 194–196. The module does not treat
`ExtremalLimitStatement`.

Notation: $b$ is a point of `Torus F I`, $b^\beta$ is `eval β b`,
$\Delta(t)=t-t^{-1}$, $|\cdot|_F$ is `residueNormalizedAbsoluteValue F`, and
$\|\cdot\|$ is the norm of the local field (`LocalGalois.localNormedField`),
with the sup norm on coordinate vectors.

## The symmetric power

`symmetricCofactor n x` is $(\sum_{k<n}x^{2k})\,x/x^n$. For $x\neq0$ the
geometric sum gives (`pow_sub_inv_pow_eq`)
$$x^n-x^{-n}=(x-x^{-1})\cdot\mathrm{symmetricCofactor}(n,x).$$
The cofactor is continuous at $1$ with value $n$ (`symmetricCofactor_one`,
`continuousAt_symmetricCofactor`). In characteristic zero $n\neq0$ for
$n>0$, and $|\cdot|_F$ is locally constant near a nonzero point
(`residueNormalizedAbsoluteValue_eventually_eq`). Hence near $1$ the cofactor
has absolute value $|n|_F$ (`eventually_abs_symmetricCofactor`), so it is
nonzero. Near $1$ also $x\neq0$ and $x+1\neq0$. For $x\neq1$ this gives
$x-x^{-1}=(x-1)(x+1)/x\neq0$. Multiplicativity of $|\cdot|_F$ and the
logarithm then give `symmetricPower`. No condition on the residue
characteristic is used.

## Multipliers of the polynomial space

`Multiplies F I ι D c` says that $f\mapsto c(b)f(b,x)$ preserves
`space F I ι D`. Characters $b\mapsto b^\beta$ are multipliers
(`multiplies_eval`, by induction over the spanning set). Multipliers are
closed under differences, products, powers and finite products. Hence
$\Delta(b^\beta)=b^\beta-b^{-\beta}$ is a multiplier (`multiplies_delta`), and
so is $\prod_r\Delta(b^{\psi_r})^{d_r}$ (`multiplies_factor`). This is the
correction factor `ExtremalData.factor`. `norm_factor_eq`,
`log_norm_factor` and `factor_ne_zero` compute its norm and its logarithm
when every $\Delta(b^{\psi_r})$ is nonzero.

## Reconstruction of the modified height

For `V : ExtremalData A` and a chamber $P$, write $\omega_j=\mathrm{index}(P,j)$,
$Y_j=\mathrm{dual}(P,j)$, $r_i$ for `restrictedRoot a (A.α i)` and $s$ for
`V.s`. `coordinate V P` assigns vectors to the index set
$\Lambda\sqcup\Omega$:
$$l\mapsto -s\sum_{\omega_j=l}Y_j,\qquad
  i\mapsto\begin{cases}-s\,c_i\,r_i&\alpha_i\in P,\\0&\text{otherwise.}\end{cases}$$

`modified_eq_coordinates` is a linear identity in $a$. Let $P$ be a chamber
in `parabolics Φ a`, and let $\ell_\omega$, $\lambda_l$, $n_r$, $\mu_i$,
$t_i$ be real numbers. Assume
$\ell_{\omega_j}=\lambda_{\omega_j}+\sum_r d_{\omega_j,r}n_r$,
$\ell_i=\mu_i$, $s\lambda_{\omega_j}=-\mathrm{weight}_{\omega_j}(H_P)$ and
$t_i=c_i(s\mu_i+s\,n_{q(i)})$. Then
$$\mathrm{modified}(a,H,\alpha,t)(P)=\sum_i\tfrac{t_i}{2}r_i
  +\sum_{\omega\in\Lambda\sqcup\Omega}\ell_\omega\,\mathrm{coordinate}(V,P)(\omega).$$
The proof expands $H_P=\sum_j\mathrm{weight}_{\omega_j}(H_P)Y_j$ by `recover`.
It regroups the sum over $j$ along the fibres of $\mathrm{index}(P,\cdot)$.
The same expansion and `pairing` give
$\sum_jd_{\omega_j,r}Y_j=\sum_{q(i)=r,\ \alpha_i\in P}c_ir_i$. Finally,
$r(-\alpha)=-r(\alpha)$ (`restrictedRoot_neg`) handles the roots outside $P$
in `modified`.

## Polynomial vectors

`exists_polynomialVector` treats one $\omega$, assuming that `positions F S`
is dense. `Denominators` supplies $f_k$ in the space with
$f_k(b,z)=u(b)\,\mathrm{walls}(b)\,w_{\omega,k}(b,z)$ near the generic limit.
Then $f'_k=\mathrm{factor}_\omega\cdot f_k$ lies in the space
(`multiplies_factor`). It satisfies
$\|f'(b,z)\|=\|u(b)\mathrm{walls}(b)\|\cdot\|W_\omega(b,z)\|$ with
$W_\omega=\mathrm{factor}_\omega\cdot w_\omega$.

`NormStatement` is applied with $T$ = `positions F S` and the function
$\|W_\omega\|$, together with the open set, the upper bounds and the lower
bound at a point $x_0$ of $U\cap K$ given by `Bounds`. It yields $g_k$ in the
space with $\|W_\omega(b,z)\|=\|g(b,z)\|$ for all $z$, eventually in $b$, and
$g_k(1,x_0)\neq0$ for some $k$. `RepresentationStatement` turns each $g_k$
into a polynomial $p_k$ in the parameter, inverse and integration
coordinates. Every specialization of the parameter coordinates has degree at
most $D$, and evaluation at `splitParameters b` and $z$ gives $g_k(b,z)$.

`extremalList` is the polynomial list indexed by $\Lambda\sqcup\Omega$ with
coordinates `V.κ`: the vectors $p_\omega$ for $\omega\in\Lambda$, and for
$i\in\Omega$ the constant vector with every entry $m_i$. Constants have
degree $0$. The witness for $\omega\in\Lambda$ is $x_0$; for $i\in\Omega$ it
is any point of the nonempty compact set, since $m_i\neq0$ in characteristic
zero. `relist_values` writes the norms of the relisted chart as the sup
norms of these vectors at $(\mathrm{splitParameters}\,b,z)$ with
$z=\theta(x,\mathrm{radicalChange}(a(b)\xi(x),n))$.

## The coordinate condition

`hasCoordinates_relist` proves `HasCoordinates` for `A.relist (extremalList …)`
with the vectors `coordinate V P`. The relisted Levi data have the same
characters, coefficients, roots and intermediate heights as `A`. The common
translation is $\sum_i\frac{t_i}{2}r_i$, where $t$ is `parameters A.χ A.c b`.
Finitely many conditions hold eventually in $b$:

* `Realizes`;
* the norm identities of `exists_polynomialVector` for every $\omega$;
* `symmetricPower` at $b^{\psi_{q(i)}}$ with exponent $m_i$, for every $i$.
  `tendsto_eval_punctured` gives $b^{\psi}\to1$ within $F\setminus\{1\}$,
  because the reduced characters avoid one on `positions`;
* $\Delta(b^{\psi_r})\neq0$ for every $r$, by the case $n=1$.

Then almost everywhere in $y,x,n$ with nonzero pulled-back test, `Realizes`
gives $w_\omega(b,z)=\rho_\omega(n^{-1})v_\omega$ and heights $H$ with the
required positivity and projection properties. It also gives
$\|w_{\omega_j}(b,z)\|^s=\exp(-\mathrm{weight}_{\omega_j}(H_P))$, so
$w_{\omega_j}(b,z)\neq0$ and $s\log\|w_{\omega_j}(b,z)\|=-\mathrm{weight}_{\omega_j}(H_P)$
(`log_of_rpow_eq_exp`). Apply `modified_eq_coordinates` with
$\ell_\omega$ the logarithms of the relisted norms,
$\lambda_l=\log\|w_l(b,z)\|$, $n_r=\log\|\Delta(b^{\psi_r})\|$ and
$\mu_i=\log\|m_i\|$:

* for $\omega_j$: $\ell=\log(\|\mathrm{factor}\|\cdot\|w\|)=\sum_rd_{\omega_j,r}n_r+\lambda_{\omega_j}$;
* for $i$: the sup norm of a constant vector over the nonempty `V.κ` is
  $\|m_i\|$;
* for $t_i$: `power` gives $\chi_i(b)=\psi_{q(i)}(b)^{m_i}$. The symmetric
  power identity and $|t|_F=\|t\|^s$ (`normalization`) give
  $t_i=c_i(s\mu_i+s\,n_{q(i)})$.
