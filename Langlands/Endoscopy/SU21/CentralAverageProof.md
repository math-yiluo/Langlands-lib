# Proof of the open-cell formula and the central average

`Langlands.Endoscopy.SU21.centralAverage F E` proves
[`CentralAverageStatement F E`](CentralAverage.md). The statement covers the two
formulas before Lemma 2.7.2 in the proof of Proposition 2.7.4 of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7, printed
pp. 61–62. The proof combines three results:

- `Langlands.Endoscopy.SU21.jacobian` ([`JacobianProof.lean`](JacobianProof.md)),
  which proves [`JacobianStatement`](Jacobian.md), the change of variables of
  p. 61;
- `Langlands.Endoscopy.SU21.jacquet` ([`JacquetProof.lean`](JacquetProof.md)),
  which proves [`JacquetStatement`](Jacquet.md), including absolute convergence
  of the intertwining integral for $\Re s>0$;
- `Langlands.Endoscopy.SU21.traceConvergenceStatement`
  ([`TraceConvergenceProof.lean`](TraceConvergenceProof.md)), absolute
  convergence of the skew-line integral for $0<\Re s<1/2$.

It also uses the Bruhat identity `Langlands.Endoscopy.SU21.bruhat`
([`BruhatProof.lean`](BruhatProof.md)). All auxiliary lemmas live in the
namespace `Langlands.Endoscopy.SU21.CentralAverageAux`. The theorem
`CentralAverageAux.centralAverage_of` derives the statement from the three
inputs. The theorem `centralAverage` applies it to the proofs above.

## Notation

Fix Haar measures $dx$ on $E$ and $dy$ on $E_0$, and unitary characters $\chi$
of $E^\times$ and $\mu$ of $E^1$. Fix $\Re s>0$, a test section $f$ for
$\varphi\otimes h$, and $b\in E$. Write $|\cdot|$ for the residue-normalized
absolute value of $E$ and $z=1+y$ (`shiftUnit`) for $y\in E_0$. The open-cell
value is
$$
 j_b(c)=\int_{E\times E_0} f\bigl(\widetilde w^{-1}n(b',c')\,\widetilde w^{-1}n(b,c)\bigr)\,db'\,dc'.
$$
The substitution `substPair` sends $(x,y)\in E^\times\times E_0$ to
$(u,u\bar u y/2)$ with $u=-2/(\bar x\bar z)$ (`substUnit`). The torus
coordinate is $t=x\bar x z/2$ (`finalTorus`).

## The absolute value is invariant under conjugation

`absE_eq_absF_norm` writes $|x|_E$ as $|N_{E/F}x|_F$. The proof runs through
the Haar modulus of multiplication by $x$ on $E$. As an $F$-linear map this
multiplication has determinant $N_{E/F}x$. Since $N(\bar x)=N(x)$, it follows
that $|\bar x|_E=|x|_E$ (`absE_conjugation`). In particular
$|\cdot|^s$ (`TateRecovery.absPower`) is invariant under the bar involution on
$E^\times$ (`absPower_barUnit`).

## The scalar identity

`scalar_identity` is a pointwise identity of complex numbers. The Jacobian
density $\rho(x,y)=|2|^{3/2}|xz|^{-2}$ times the inducing factor
$\chi(t)\mu(t/\bar t)^{-1}|t|^{s+1}$ equals
$$
 d\cdot\chi(x\bar x)|x|^{2s}\cdot\xi(z)|z|^{s-1},\qquad
 d=\chi(2)^{-1}|2|^{1/2-s}.
$$
Three facts give it. First, $t/\bar t=z/\bar z$ (`ratio_finalTorus`), because
$\bar 2=2$ (`barUnit_two`). Second, $\xi(z)=\chi(z)\mu(z/\bar z)^{-1}$ by the
definition of `inducingChar`. Third, $|t|=|x|^2|z|\,|2|^{-1}$ by the invariance
above. The exponents of $|2|$, $|x|$ and $|z|$ then add up to $1/2-s$, $2s$ and
$s-1$.

## The group identity

`cell_substPair` evaluates the integrand of $j_b(c)$ at `substPair (x, y)`.
The Bruhat statement, applied to $(x,y)$ and to $(u,u\bar uy/2)$, gives
$$
 \widetilde w^{-1}n(u,u\bar uy/2)=m(t)\,n(b_0,c_0)\,\widetilde w^{-1}n(x,-x\bar xy/2).
$$
Moreover $n(x,-x\bar xy/2)\,n(b,c)=n\bigl(x+b,\;c-x\bar xy/2+(x\bar b-\bar xb)/2\bigr)$
by the group law of the unipotent radical (`n_mul`). The equivariance of the
test section and its values on the open cell then give the integrand as
$$
 \chi(t)\mu(t/\bar t)^{-1}|t|^{s+1}\,\varphi(x+b)\,
 h\bigl(c-x\bar xy/2+(x\bar b-\bar xb)/2\bigr).
$$

## The first formula

This is the first part of `centralAverage_aux`. Fix $c$ and let $G$ be the
integrand of $j_b(c)$ on $E\times E_0$. The Jacquet statement makes $G$
integrable for $dx\,dy$. The Jacobian statement says that `substPair` pushes
$\rho\cdot(d^\times x\,dy)$ forward to $dx\,dy$, and that `substPair` is
measurable. Hence $\rho\cdot(G\circ\mathrm{substPair})$ is integrable for
$d^\times x\,dy$ and has the same integral as $G$. The scalar and group
identities give $\rho\cdot(G\circ\mathrm{substPair})=d\cdot K_b(c,\cdot)$
pointwise. Since $d\neq0$, $K_b(c,\cdot)$ is integrable and
$j_b(c)=d\int K_b(c,x,y)\,d^\times x\,dy$.

Lean equips $E^\times$ with its own `MeasurableSpace` instance, while the
statement uses `borel Eˣ`. So `centralAverage_aux` takes an arbitrary Borel
measurable structure on $E^\times$, and `centralAverage_of` instantiates it
with `borel Eˣ`.

## Convergence of Tate's integral

`integrable_tateIntegrand_translate` proves that
$x\mapsto\varphi(x+b)\chi(x)|x|^s$ is integrable for $d^\times x$ when $\chi$
is unitary and $\Re s>0$. By `TateRecovery.tateIntegral_to_additive`, it is
enough to integrate the function $\varphi(x+b)\chi(x)|x|^{s-1}$, extended by
$0$ at $x=0$, against $dx$. Let $C$ bound $|\varphi|$. Choose $R\ge1$ that
bounds $|b|$ and $|x|$ on the support of $\varphi$. By the ultrametric
inequality, $\varphi(x+b)\neq0$ forces $|x|\le R$. The function is therefore
dominated by $C|x|^{\Re s-1}$ on $P=\{x\neq0,\ |x|\le R\}$.

`integrableOn_rpow_ball` shows that $|x|^{\alpha-1}$ is integrable on $P$ for
any additive Haar measure and any $\alpha>0$. Let $r=|\varpi|<1$ for a
uniformizer $\varpi$, and $D_n=\{|x|\le Rr^n\}$. Multiplication by $\varpi^n$
gives $\operatorname{vol}(D_n)=r^n\operatorname{vol}(D_0)$, since its Haar
modulus is the absolute value. On the compact shell
$S_n=\{Rr^{n+1}\le|x|\le Rr^n\}$ the integrand is at most
$(Rr^n)^\alpha(Rr^{n+1})^{-1}$. So the integral over $S_n$ is at most a
constant times $(r^\alpha)^n$. These bounds form a convergent geometric
series. The shells cover $P$, so `integrableOn_iUnion_of_summable_integral_norm`
concludes.

## The central average

This is the second part of `centralAverage_aux`; assume $0<\Re s<1/2$. Write
$K_b(c,p)=A(p)\,h(c-k(p))$ for $p=(x,y)$. Here
$A(x,y)=\varphi(x+b)\chi(x\bar x)|x|^{2s}\cdot\xi(z)|z|^{s-1}$ is a product
function and $k(x,y)=x\bar xy/2-(x\bar b-\bar xb)/2$.

The first factor of $A$ is integrable by the Tate bound with $2s$, since
$\chi(x\bar x)$ is unitary. The second factor is integrable by the
trace-convergence statement, since $\xi$ is unitary. Hence $A$ is integrable for
$d^\times x\,dy$ (`Integrable.mul_prod`).

The kernel is continuous, hence measurable: it is built from $\varphi$, $h$,
the characters, the absolute value, conjugation and $y\mapsto z^{\pm1}$. By the
product integrability criterion (`integrable_prod_iff'`), $K_b$ is jointly
integrable on $E_0\times(E^\times\times E_0)$. For fixed $p$, $c\mapsto K_b(c,p)$
is a translate of $h$ times $A(p)$. Moreover
$\int\|K_b(c,p)\|\,dc=\|A(p)\|\int\|h\|$ by translation invariance of $dc$.

By the first formula, $j_b=d\int K_b(\cdot,p)\,dp$. It is integrable
(`Integrable.integral_prod_left`). Fubini's theorem
(`integral_integral_swap`) and translation invariance then give
$$
 \int_{E_0}j_b(c)\,dc=d\int A(p)\Bigl(\int_{E_0}h(c)\,dc\Bigr)dp
 =d\Bigl(\int_{E_0}h\Bigr)A(s,\xi)\,Z_E(2s,\nu,\varphi_b).
$$
The last step splits the integral of the product function $A$
(`integral_prod_mul`) into the skew-line integral `lineIntegral` and Tate's
integral.
