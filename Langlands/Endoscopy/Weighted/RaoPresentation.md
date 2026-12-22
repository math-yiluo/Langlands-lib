# A common unipotent chart for the test and the height comparison

`RaoPresentationStatement` is a derived reduction for the deformation
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195. The unipotent parameter and the order of
integration come from Arthur, *The local behaviour of weighted orbital
integrals*, §5, pp. 245–247, and §6, pp. 250–253. The file states the
reduction. It does not prove it or derive the unipotent orbital measure
formula assumed in `LeviAverage`.

## Geometry and test

Use `ParabolicMeasures` for second countable locally compact Hausdorff
groups $M,G$ with Levi embedding $i_M$, compact subgroup $K$, radical
$U_P$, and corresponding stabilizers $A,H$. The ambient twisted space
is Hausdorff. Use `RaoData` with shift $a(b)$, unipotent parameter
$\xi(x)$ and radical $N$ in a group $G_0$ of rational points with its
topological group law. Use `LeviAverage` on the very same compact,
unipotent and radical measures, writing $r(x),l(y),k(y),s(n)$ for its
maps. Denote $i_M(r(x))$ by $m(x)$.

`RaoModel` requires a closed group embedding $j:G_0\to G$ with
$j(n)=s(n)$ on $N$, and an origin $d$ in the twisted space commuting
with $j(G_0)$. Set $i(g)=d j(g)$. For a base point $p_0$ fixed under
conjugation by $H$ the hypothesis on the unshifted orbit is
$$ m(x)^{-1}p_0m(x)=i(\xi(x)) $$
for $\nu$-almost every $x$. For each $b$, almost every $m(x)$ commutes
with $j(a(b))$. The moving orbit $P$ has point $j(a(b))p_0$ and scalar
$c\,R.\mathrm{factor}(b)$ near one in general position. Its locally
constant unitary character $\omega$ kills $U_P$ and, as part of
`MovingOrbit`, kills $H$. Its test $f$ is locally constant and
compactly supported. The map $k$ is continuous.

The input functions in `RaoData` can both be zero. `RaoModel.chart`
replaces them by
$$ \kappa(x)=\omega(m(x)), \qquad
 h(y,g)=f(k(y)^{-1}i(g)k(y))\,\omega(k(y)). $$
`Regular` asserts measurability and boundedness for $\kappa$ and local
constancy and compact support for $h$. Indeed $\omega\circ i_M$
descends continuously to $A\backslash M$. Compose with the measurable
Levi quotient map evaluated at the identity of the compact Levi
subgroup. Compactness of the parameter space and the closed embedding
$i$ control the support of $h$. The formula on the shifted orbit
follows by commuting $j(a(b))$ past $m(x)$. Since $d$ commutes with
$j(G_0)$, $i$ also intertwines conjugation by $n$ with conjugation by
$j(n)$.

## Simultaneous conclusion

The statement gives `Regular` and one `Box` for the new test. Its
`DensityData` have a `Presentation` with maps $j,i,m,k$ and constant
$c$ for the ambient quotient measure and a `Reference` with map
`LeviAverage.marginal` for the parabolic marginal. In particular the
compact volume in the latter is the one in `RaoQuotientStatement`.
The reference region is compact of finite positive mass.

For the compact bounds take a compact set of positive finite quotient
measure in $A\backslash M$ and one of positive finite Haar measure in
$U_P$. Such sets exist by local compactness, second countability,
regularity and nonvanishing of the measures. A compact set in the
quotient is covered by the image of a compact set in $M$, using the
open quotient map and finitely many relatively compact neighborhoods.
When the marginal lies in the chosen rectangle, $r(x)l(y)$ therefore
lies in $A$ times a fixed compact set. Also
$i_M(l(y))^{-1}s(n)i_M(l(y))$ lies in a fixed compact set. Since the
Levi average is over a compact group and $i_M(A)\subseteq H$, the
orbit equation bounds $i(\xi(x))$ in a compact set almost everywhere
on this preimage. Right multiplication by $s(n)$ then bounds
$i(\xi(x)n)$ in a compact set. Pulling back by the two closed
embeddings gives compact bounds for $x,n$ to include in
`RaoChartStatement`. The two pushforwards in `RaoQuotientStatement`
supply the asserted measure identities. The calculation of chamber
heights in these coordinates is separate.
