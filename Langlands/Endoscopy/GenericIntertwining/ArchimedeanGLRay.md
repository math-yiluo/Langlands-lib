# Exponential rates of tempered GL coefficients

For the GL factors of the tempered Levi data in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, [§§1.7 and 2.5](https://arxiv.org/abs/2410.13504),
one can test a predicted exponential rate against the
[$L^{2+\varepsilon}$ condition](../../Representation/RealReductive/Tempered.md).
The following test is derived from the Library's
[coefficient decay theorem](../../Representation/RealReductive/CoefficientRayDecay.md).

Let $F=\mathbb R$ or $\mathbb C$, and let $\pi$ be an irreducible unitary
tempered Hilbert representation of $\mathrm{GL}_n(F)$. For a real vector
$d$ the matrix `diagonalRay` is $a(t)=\operatorname{diag}(\exp(td_i))$,
as follows by exponentiating the diagonal matrix term by term. For
$K$-finite vectors $x,y$ put $f(t)=\langle x,\pi(a(t))y\rangle$.
`HasExponentialLowerBound f s` means that along some sequence $t_m\to+\infty$
one has $|f(t_m)|\ge\varepsilon\exp(st_m)$ for all sufficiently large $m$
and a fixed $\varepsilon>0$. Then `tempered_diagonal_rate` gives

$$
s\le -\rho(d),\qquad
\rho(d)=[F:\mathbb R]\sum_{i=0}^{n-1}d_i\left(i-\frac{n-1}{2}\right).
$$

Indeed, irreducibility and admissibility give an infinitesimal character
and a central character. The former gives finiteness under the enveloping
algebra center, while the latter has modulus one on the split component
by unitarity. Thus `tempered_coefficient_decay` applies the decay theorem
to the continuous, bi-$K$-finite coefficient. Take the
[lower triangular minimal pair](ArchimedeanGLDiagonal.md), whose half-sum
is the displayed $\rho$. For $\rho(d)>0$ this gives
$\exp(2\rho(d)t/p)|f(t)|\to0$ for every $p>2$. Eventual boundedness
forces $s\le-2\rho(d)/p$ by the lower bound. Pass to the right limit
at $2$. If $\rho(d)\le0$, the uniform bound $\|x\|\|y\|$ already forces
$s\le0$.

For $a(t)^{-1}$ the same estimate follows by interchanging $x$ and $y$
and conjugating the coefficient. `real_tempered_diagonal_inv_rate` and
`complex_tempered_diagonal_inv_rate` specialize this estimate using
connectedness of the underlying algebraic groups to supply inner type.
