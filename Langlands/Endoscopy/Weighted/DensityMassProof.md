# Proof of the mass comparison in unipotent coordinates

`Langlands.Endoscopy.Weighted.Unramified.densityMass` proves
[`DensityMassStatement`](DensityMass.md), the comparison of mass used
to pass to the polynomial coordinates of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5. The
two parts are `densityComparison` and `densityPositive`. The proof
works directly with the density $d$ of $\nu$ on $T$ and the bound
$d\le\tau(K)$ there. It uses neither the joint measure of
`DensitySectionStatement` nor an inverse of $f$.

## A fibre estimate

The private lemma `fibre_bound` is a statement about sigma-finite
measures $\nu,dx$ on $X$, $\tau$ on $Z$ and $du$ on $N$. Suppose
$\nu|_T=(dx|_T)\cdot d$ with $d$ measurable and $d\le\tau(K)$ on the
measurable set $T$. Let $S\subset(X\times Z)\times N$ be measurable and
put
$$
  \varphi(x,n)=\tau\{z \mid ((x,z),n)\in S\}.
$$
This is measurable in $(x,n)$ by `measurable_measure_prodMk_left`. The
lemma takes the measurable set
$$
  Q=\{(x,n)\mid x\in T,\ \tau(K)\le\varphi(x,n)\}.
$$
If $x\in T$ and $((x,z),n)\in S$ for every $z\in K$, then
$K\subset\{z\mid((x,z),n)\in S\}$, so $(x,n)\in Q$. The set of such
$(x,n)$ need not be measurable; Mathlib's proof of `Measure.prod_prod`
uses the same replacement by a level set of a fibre measure.

The bound $(\nu\otimes du)(Q)\le(dx\otimes\tau\otimes du)(S)$ is a
computation with lower integrals. The fibre $Q_x$ is empty for
$x\notin T$, so
$$
  (\nu\otimes du)(Q)=\int_T du(Q_x)\,d\nu(x)
  =\int_T d(x)\,du(Q_x)\,dx(x).
$$
For $n\in Q_x$ one has $d(x)\le\tau(K)\le\varphi(x,n)$, so
$d(x)\,du(Q_x)\le\int\varphi(x,n)\,du(n)$ for every $x$. Integrating
over $X$ and computing $(dx\otimes\tau\otimes du)(S)$ fibrewise in $x$,
then as a measure of $\tau\otimes du$ evaluated in the other order
(`Measure.prod_apply` and `Measure.prod_apply_symm`), gives
$$
  \int_X\int_N\varphi(x,n)\,du(n)\,dx(x)=(dx\otimes\tau\otimes du)(S).
$$

## The distribution bound

For `densityComparison` let $G$ be a measurable set containing
$W\cap h^{-1}(E)$ with the same $dz$-measure (`toMeasurable`), and apply
`fibre_bound` to $S=e^{-1}(G)$. Since $f$ pushes
$dy\otimes\nu\otimes du$ to $\rho$, the left side is the measure of
$f^{-1}(L\cap g^{-1}(E))$. Almost surely on this set, `Reference.inside`
gives $x\in T$ and $e((x,z),n)\in W$ for all $z\in K$, and
`Reference.Matches` gives $h(e((x,z),n))=g(f(y,x,n))\in E$. Hence the
point $(y,(x,n))$ lies in $Y\times Q$ almost surely, and
$$
  \rho(L\cap g^{-1}(E))\le dy(Y)\,(\nu\otimes du)(Q)
  \le dy(Y)\,(dx\otimes\tau\otimes du)(e^{-1}G)=dy(Y)\,dz(W\cap h^{-1}(E)),
$$
the last equality by the volume formula for the measurable equivalence
$e$ (`MeasurePreserving.measure_preimage_equiv`) and the choice of $G$.

## Positive mass

For `densityPositive` take the constants $\delta>0$ and $0<c\le M$ of
`PositiveMass` on the left. Eventually in the filter the functions
match, and the distribution bound with $E=[c,M]$ gives
$$
  \delta\le\rho\{x\in L\mid c\le g_b(x)\le M\}
  \le dy(Y)\,dz\{w\in W\mid c\le h_b(w)\le M\}
  \le(1+dy(Y))\,dz\{w\in W\mid c\le h_b(w)\le M\}.
$$
Since $dy$ is finite, $1+dy(Y)$ is finite and nonzero, so
$\delta/(1+dy(Y))$ is a positive lower bound with the same interval.
`densityPositive` takes the distribution bound as a hypothesis, and
`densityMass` combines it with `densityComparison`.
