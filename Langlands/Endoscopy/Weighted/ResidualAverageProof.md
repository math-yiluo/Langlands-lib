# Averaging inflated tests in weighted Lie orbital integrals

`Langlands.Endoscopy.Weighted.residualAverage` proves
[`ResidualAverageStatement`](ResidualAverage.md). It identifies the two
normalized integrals over the compact open subgroup $K$ with the weighted
Lie integral of the inflated finite average. The change of variables holds
for each $k$ in the whole group $G$.

## Integrability on the orbit and translation

Write $R$ for inflation by $p:T\to A$ followed by extension by zero. For
$z\in A$ put $U_z=\{y\in T\mid p(y)=z\}$, viewed as a subset of $L$.
The lemma `inflation_eq_sum` writes $R\psi=\sum_z\psi(z)1_{U_z}$.
The second part of [`CentralProjection.lieFactors`](CentralProjection/LieFactorsProof.md)
applies to each compact open $U_z$. It uses the closed orbit, the locally
finite quotient measure and the right invariance of the vertices under
$K_0$. Multiplying by the coefficients and adding gives integrability of
the weighted orbital integrand for every $R\psi$.

Let $J_Y$ denote `weightedLieIntegral` and $M(k)=J_Y(y\mapsto R\varphi(k^{-1}y))$.
In $M(k^{-1})$, `translate_integral` composes the integrand with right
translation by $k$ on $G_x\backslash G$. This homeomorphism preserves
$\nu$ by hypothesis. On a representative $g$ the test now evaluates at
$k(gk)^{-1}x=g^{-1}x$, while the vertices become $Y(G_xgk)$. The
external discriminant factor stays fixed. This gives $M(k^{-1})=S(k)$,
where $S$ uses the translated vertices and the original inflated test.

## Integration over the compact subgroup

The lemma `finite_average` treats a function $f:G\to\mathbb C$ satisfying
$f(k)=c(\pi(k))$ on $K$. The open kernel gives a neighbourhood of each
$k$ in $K$ on which $f$ is constant. Thus $f$ is continuous on the compact
measurable set $K$ and integrable there. Choose a lift $r_b\in K$ of each
$b\in B$. For $k\in K$, right multiplication by $\pi(k)$ permutes $B$, so
\[
  \sum_{b\in B} f(r_b k)=\sum_{b\in B}c(b\pi(k))=\sum_{b\in B}c(b).
\]
Left multiplication by $r_b$ preserves $K$ and its restricted Haar measure.
Integrating the identity gives
$|B|\int_K f\,dg=\operatorname{vol}_{dg}(K)\sum_b c(b)$.
Both normalizing factors are finite and positive.

Apply this calculation with $\varphi_b(z)=\varphi(bz)$ and
$c(b)=J_Y(R\varphi_b)$. Equivariance gives
$R\varphi(ky)=R\varphi_{\pi(k)}(y)$ on $T$, and stability under $k^{-1}$
ensures that both sides vanish off $T$. Hence $M(k)=c(\pi(k)^{-1})$ and
$S(k)=c(\pi(k))$ on $K$. Inversion permutes $B$, so the two normalized
integrals equal the mean of $c$. The integrability proved on the orbit
allows the finite sum to pass through the integral, giving
$J_Y(R(|B|^{-1}\sum_b\varphi_b))$. The subgroup $K_0$ may differ from $K$.

## Source

J.-L. Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, Ann. Inst. Fourier **59** (2009), §5.2, p. 1785
(inflation and the orbit test), §5.5, pp. 1792–1793 (translation of the
weight), and §5.6, pp. 1793–1794 (finite average). The theorem isolates
these identities for equivariant finite reduction data. The subsequent
expansion in Levi terms lies outside its scope.
The source is `waldspurger-2009-changement-integrales-ponderees`, SHA-256
`583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`.
