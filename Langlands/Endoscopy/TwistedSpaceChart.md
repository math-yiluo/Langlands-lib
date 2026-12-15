# Conjugation and stabilizers in a left chart

`Langlands.Endoscopy.TwistedSpace.chart_formulas` proves `ChartStatement`
for any group $G$, twisted space $X$ under $G$ and point $\delta\in X$.
The proof uses only the group and the two actions on points. The change of
origin specializes the formula for $\operatorname{ad}_{g\gamma g'}$ to
$g'=1$ in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), I.1.1, pp. 2–3. The stabilizer here is their full
$Z_G(\gamma)$, which they distinguish from its identity component on p. 3.
The source is `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.

## Change of origin

Write $c_\delta(a)=a\delta$ and $\theta=\operatorname{ad}_\delta$.
By definition $\theta(g)=c_\delta^{-1}(\delta g)$. Applying the chart
back gives $\delta g=\theta(g)\delta$ (`right_eq_left_ad`). Commutation
of the actions now gives
$$
(a\delta)g=a(\delta g)=(a\theta(g))\delta
          =(a\theta(g)a^{-1})(a\delta).
$$
Injectivity of $c_{a\delta}$ identifies the new automorphism with
$\operatorname{Int}(a)\circ\theta$ (`ad_left`). The left action law gives
$c_{a\delta}(b)=b(a\delta)=c_\delta(ba)$ (`chart_left`).

## Conjugation and the full centralizer

For the right action by conjugation, `conj_chart` computes
$$
x^{-1}(a\delta)x=(x^{-1}a)(\delta x)
                =c_\delta(x^{-1}a\theta(x)).
$$
The last coordinate is `TraceFormula.twistedConj` applied to $\theta,x,a$.
Since $c_\delta$ is injective, this point equals $c_\delta(b)$ exactly
when $x^{-1}a\theta(x)=b$ (`conj_chart_eq_iff`). Three consequences follow.

* Quantifying over $x\in H$ gives `isConjugate_chart_iff` for every
  subgroup $H\le G$. The same $x$ witnesses both orbit relations.
* Taking $b=a$ gives the membership criterion for each $x\in G$ on both
  sides of $Z_G(a\delta)=Z_G^\theta(a)$. Subgroup extensionality gives
  `centralizer_chart`.
* Taking $a=b=1$ and using $c_\delta(1)=\delta$ reduces membership in
  $Z_G(\delta)$ to $x^{-1}\theta(x)=1$, equivalently $\theta(x)=x$
  (`mem_centralizer_iff_ad_eq`).
