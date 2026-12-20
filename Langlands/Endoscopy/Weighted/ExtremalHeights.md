# Logarithmic coordinates from extremal vectors

`Unramified.ExtremalHeightsStatement` states a conditional reduction of a
single orbital deformation in characteristic zero. It uses the extremal
vector calculation in Arthur, *The local behaviour of weighted orbital
integrals*, (3.1)–(3.9), pp. 236–239 and Corollary 4.3, p. 244, in the
symmetric root convention of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.5, pp. 194–196. The statement
isolates the passage to polynomial norms and the limit. It supplies neither
a proof nor a construction of the representations, orbit coordinates or
rank-one orders for a particular group.

## Inputs

For `A : C.LeviData Φ a`, `ExtremalData A` specifies real linear weights
$\lambda_\omega$ on $a$, representations of the rational points on a common
finite coordinate space and unit vectors $v_\omega$. The characterizations
used here are the following identities. For each chamber $P$, write
$\omega_j=\mathrm{index}(P,j)$ and $Y_j=\mathrm{dual}(P,j)$. The formula
$x=\sum_j\lambda_{\omega_j}(x)Y_j$ holds on $a$. On the test support,
`Realizes` identifies the raw vector in the changed variables with
$w_\omega(b,z)=\rho_\omega(n^{-1})v_\omega$ and requires

$$
  \|w_{\omega_j}(b,z)\|^s=\exp(-\lambda_{\omega_j}(H_P)).
$$

Here $z=\theta(x,\mathrm{radicalChange}(a(b)\xi(x),n))$ and $s>0$ gives
$|t|_F=\|t\|^s$ for the residue normalized absolute value. The original
heights have positive negatives and the intermediate heights agree under
projection as in `HasCoordinates`. These conditions are generic in $b$ and
hold almost everywhere in the original integration variables.

Write $r_i$ for `restrictedRoot a (A.α i)` and $\chi_i=\psi_{q(i)}^{m_i}$
for the characters evaluated on the torus, with $m_i>0$. The reduced
characters avoid one on `positions`. The nonnegative integral orders satisfy

$$
 d_{\omega_j,r}=\lambda_{\omega_j}\left(\sum_{q(i)=r,\ \alpha_i\in P} c_i r_i\right).
$$

This is the pairing convention when the listed roots are oriented opposite
to the reference chamber. Only the identities are required. Set
$\Delta(t)=t-t^{-1}$ and
$W_\omega=(\prod_r\Delta(\psi_r(b))^{d_{\omega,r}})w_\omega$.

* `Denominators` gives a Laurent polynomial numerator for each raw vector,
  of degree at most $D$ in $z$, after multiplication by a function continuous
  and nonzero at one and finitely many primitive wall factors. The equality
  holds for all $z$ near the generic central limit, with a common neighborhood.
* `Bounds` requires an eventual upper bound for $\|W_\omega\|$ at each $z$
  in an open set, and a positive eventual lower bound at one such $z$ in
  the compact set of the chart. The open set can vary with $\omega$.

## Conclusions and calculation

`SymmetricPowerStatement` gives
$\log|\Delta(t^m)|_F=\log|m|_F+\log|\Delta(t)|_F$ for $m>0$ and $t$ near
but unequal to one, with both differences nonzero. Indeed the geometric
sum at $t^2$ tends to $m$, whose absolute value is locally constant there.
This keeps the correction even if the residue characteristic divides $m$.

`ExtremalCoordinatesStatement` assumes the generic locus is dense and the
compact set is nonempty. Multiplying the numerators by the correction
factors preserves the degree in $z$. The norm and representation statements
of `TorusCancellation` give polynomial vectors with norms $\|W_\omega\|$
and nonzero specializations at the witnesses. With
$t_i=c_i\log|\Delta(\chi_i(b))|_F$, reconstruction gives

$$
 H_P-\sum_{\alpha_i\in P}t_i r_i
 =-s\sum_j\log\|W_{\omega_j}\|Y_j
   -s\sum_{\alpha_i\in P}\log\|m_i\|\,c_i r_i.
$$

The symmetric `modified` height adds $\frac12\sum_i t_i r_i$ to this
expression, a common translation. Constant vectors with entries $m_i$
account for the last sum. `relist` changes just the list of polynomials
and its parameter indexing. All measures, the density, test, chart map
and Levi data persist. The conclusion is `HasCoordinates` for this list.

`ExtremalLimitStatement` requires a root set, a Levi center and separation
of constants, which supplies the density via `SpecializeLimitStatement`.
Combining the coordinate conclusion with `ChartReductionStatement` and
`RadicalLimitStatement` gives successive integrability for all intermediate
terms and a `CompactValue` at the generic limit of the original deformation,
together with convergence to that value. Identifying a separately given
unshifted distribution with this defining limit requires its own argument.
