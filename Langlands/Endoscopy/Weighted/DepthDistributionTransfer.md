# Transfer on regular Lie parameters of bounded depth from below

`DepthDistributionTransferStatement` concerns the regular Lie step of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
VII.9.2, p. 924. It uses the transpose and coefficient of III.6.4,
p. 384, in coordinates on the measure lines. The depth assertion is
derived from the successive toral labels of Waldspurger, *Endoscopie et
changement de caractéristique, intégrales orbitales pondérées*, §7.1,
pp. 1809–1811.

For a regular stable Levi parameter over $F$, `RegularParameter.depthSet`
at $r\in\mathbf Q$ requires a representative $X$ over the separable
closure such that

$$ v_F(X(\chi))\ge r\quad\text{for every integral character }\chi. $$

The valuation is the extension of the normalized valuation of $F$.
This condition is independent of the representative since the Levi Weyl
group permutes the characters. Depth zero gives the integral locus.
Large positive $r$ restricts all the toral coordinates to small balls.

Let $F,L$ have common residue cardinality $|k|$, with $L$ of characteristic
zero and `ComparisonFields` supplied. Assume a simple coroot matching,
character ranks at most $N$, residue prime $p>\max(2,\mathrm{eventualBound}(N))$
and lattice compatibility at $p$. The statement supplies both parameter
maps $j,j'$ and `PairedMatching`. Each map carries the first depth set
onto the second at every $r$. Matching across fields preserves membership
at every $r$ on the first side, hence also along the paired graph. There
is a clearing of the simple scales, and every such clearing gives the
fixed lattice coefficient $c$.

In $L$, suppose the indexed regular orbital evaluations detect their test
quotients and tests match both ways on corresponding parameters. A single
linear equivalence from the second test quotient to the first then has
transpose carrying the first generators to their partners. For every $r$
it sends the span of the first generators at depth at least $r$ onto the
corresponding second span.

At a given $r$, supply unramified stable families on the same diagrams in
both fields with frames related by the real isogeny. Assume individual
weighted facet independence for both data. Require `PairedAt` only at
integral parameters in the respective depth sets. The equation
$U(p_1)=cW(jp_1)$ on the first depth set over $F$ implies
$X(q_1)=cY(j'q_1)$ on the first depth set over $L$. If linear forms $S,S'$
evaluate on the generators in these two target sets as $X,Y$, then
$S(\delta)=c S'(T^*\delta)$ on the first target span, with $c$ expressed
using any clearing. No assertion about singular distributions or the
exponential map is made here.
