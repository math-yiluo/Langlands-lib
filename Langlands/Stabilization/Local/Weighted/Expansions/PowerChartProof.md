# Proof of the change of variables for rational roots

`powerChart` proves [`PowerChartStatement`](PowerChart.md) in every universe
level of the field, as `PowerChartStatement.{u}`.

## Source and normalization

The statement compares two descriptions of the logarithmic germs in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), `moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`
(PDF page = printed page + 28):

- II.3.1, printed pp. 276–277 (PDF pp. 304–305): the spaces $U_J$ spanned
  by germs at one of products of $\log|\alpha_i(a)-\alpha_i(a)^{-1}|_F$ for
  roots $\alpha_i$ of $A_{\widetilde M}$, the admissible domains
  $|\alpha(a)-1|_F>c\,d(a)$ and equivalence modulo $C\,d(a)^r$;
- II.3.3, printed pp. 282–283 (PDF pp. 310–311), and II.3.4, printed p. 284
  (PDF p. 312): the same definitions for the rescaled roots
  $\Sigma(A_M,B)$ and $\Sigma(A_M,B_{\mathcal O})$, written in the coordinate
  $a=\exp(H)$ through $\exp(\pm\langle H,\alpha_i\rangle)$. These roots are
  rational, in general not integral, characters.

Throughout, $F$ is a non-archimedean local field of characteristic zero
with residue cardinality $q$, and $|x|_F$ is
`residueNormalizedAbsoluteValue F`, normalized by $|\varpi|_F=q^{-1}$ for a
uniformizer $\varpi$; this is the absolute value $|\cdot|_F$ of the source.
In coordinates $t\in(F^\times)^I$, a rational character $\chi\in\mathbb Q^I$
is evaluated by `rationalEval`,
$\exp\bigl(\sum_i\chi_i\log t_i\bigr)$, where $\log t_i$ is the inverse of
the chart $x\mapsto\exp(x)-1$ applied to $t_i-1$. The coordinate radius is
$\sum_i|t_i-1|_F$. For a positive integer $N$ the factor
$|N|_F=q^{-v_F(N)}$ lies in $(0,1]$ and is less than one exactly when the
residue characteristic divides $N$; the proof allows this case.

Write $P(t)=t^N$ on $(F^\times)^I$.

## The two filters at one

`Powers.power_local` works in the normed field structure
`localNormedField F`, which is complete. The map $x\mapsto x^N$ has strict
derivative $N\ne0$ at one because $F$ has characteristic zero. The inverse
function theorem then gives that its image of the neighbourhood filter of
one is that filter, and that it is injective on a neighbourhood $V$ of one.

`Powers.power_torus` passes to units through the open embedding
$F^\times\to F$. The power map is a homomorphism of $F^\times$, so the
previous filter identity shows that it is an open map. A finite product of
open maps is open, so $P$ is open on $(F^\times)^I$. It is injective on the
neighbourhood $W$ of points all of whose coordinates lie in $V$.

In `powerChart`, continuity of $P$ and openness at the identity give
`map P (𝓝 1) = 𝓝 1`.

For `atOne`, the infimum of the neighbourhood filter at one and the almost
everywhere filter of a Haar measure, `Powers.map_local` treats a
homomorphism $f\colon G\to H$ of commutative topological groups with Haar
measures, where $G$ is locally compact and second countable, that is an
open embedding. The pullback of a Haar measure of $H$ is a Haar measure of
$G$, so by mutual absolute continuity of Haar measures it has the same null
sets as any chosen Haar measure of $G$. Pushing its almost everywhere filter
forward gives the almost everywhere filter of the Haar measure of $H$
restricted to the open image, and intersecting with the neighbourhood filter
of one removes the restriction. Hence $f$ maps
$\mathcal N(1)\sqcap\mathrm{ae}$ of $G$ onto that of $H$.

`Powers.power_map` uses van Dantzig's theorem
(`Langlands.Topology.LocallyProfiniteProof.vanDantzig`) to choose a compact open subgroup $K$
of $(F^\times)^I$ contained in $W$. The inclusion $i$ of $K$ and $P\circ i$
are open embeddings: $P\circ i$ is continuous, injective since $K\subseteq W$,
and open. Applying `Powers.map_local` to both and factoring
$P\circ i$ through $i$ gives `map P (atOne F I) = atOne F I`.

## The linear equivalence on germs

`Powers.power_equiv` composes germs with $P$, which is defined because $P$
sends `atOne` into itself. This map is linear. It is injective because
`v ∘ P` and `w ∘ P` agree eventually along `atOne` exactly when `v` and
`w` agree eventually along the image filter, which is `atOne`. It is
surjective because for a representative $f$ the function
$f\circ(P|_W)^{-1}$, built with `Function.invFunOn`, pulls back to a function
equal to $f$ on $W$, and $W$ belongs to `atOne`. The resulting linear
equivalence sends `germ F I f` to `germ F I (f ∘ P)` by definition.

## The character formula

`Powers.rational_power` takes $\chi=m/N$. By the additivity and the
integral evaluation of `rationalCharacterLaws`, induction gives
$\operatorname{rationalEval}(n\chi)(s)=\operatorname{rationalEval}(\chi)(s)^n$
for $s$ near one, and $N\chi=m$ gives
$\operatorname{rationalEval}(\chi)(P(t))^N=m(P(t))=m(t)^N$ for $t$ near one,
where the last step is `Powers.eval_power`. Both
$\operatorname{rationalEval}(\chi)(P(t))$ and $m(t)$ tend to one, so they lie
in $V$ for $t$ near one, and injectivity of $x\mapsto x^N$ on $V$ gives
$\operatorname{rationalEval}(m/N)(P(t))=m(t)$. The neighbourhood depends
on $m$.

## The radius formula

`Powers.abs_power` shows $|x^N-1|_F=|N|_F\,|x-1|_F$ for $x$ near one. Write
$x^N-1=(x-1)\sum_{i<N}x^i$. The absolute value is continuous (it is the
distance to zero for the metric of `residueNormalizedMetric`) and the
geometric sum tends to $N$, so $|\sum_{i<N}x^i-N|_F<|N|_F$ near one. The
ultrametric inequality then gives $|\sum_{i<N}x^i|_F=|N|_F$.
`Powers.radius_power` applies this to each coordinate and sums.

## Radii and power-saving equivalence

For a radius $d$, $d\circ P$ is nonnegative and tends to zero at one because
$P$ tends to one there.

`Powers.domain_power` applies `Powers.abs_power` to $\alpha(t)$ for the
finitely many $\alpha\in S$, using $\alpha(P(t))=\alpha(t)^N$. Dividing by
$|N|_F>0$ gives, for $t$ near one,
$$P(t)\in\operatorname{domain}(S,d,|N|_F\,c)\iff
t\in\operatorname{domain}(S,d\circ P,c).$$

`Powers.saving_power` shows that `SavingAt S d r f` and
`SavingAt S (d ∘ P) r (f ∘ P)` are equivalent with the same exponent $r$.
For the forward direction, given $c>0$ it takes the bound for $f$ on the
domain with parameter $|N|_F\,c$ and pulls it back along $P$, which tends to
one. For the converse it takes the bound for $f\circ P$ with parameter
$c/|N|_F$ and pushes it forward using `map P (𝓝 1) = 𝓝 1`. The constant
$C$ is unchanged in both directions. Applied to $f-g$, whose pullback is
$f\circ P-g\circ P$, this gives the equivalence of `Equivalent S d f g`
and `Equivalent S (d ∘ P) (f ∘ P) (g ∘ P)`.
