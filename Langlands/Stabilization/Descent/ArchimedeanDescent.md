# Archimedean limits in geometric descent

`ArchimedeanDescentStatement` isolates the finite sums and limit passage in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VI.6.9, printed pp. 716–719. It concerns one endoscopic Levi in VI.6.6 (2).
The ambient field is a number field, and `LeviSeries` supplies the global
data over a group with a topology. Write $X$ for the assumed finite set
`s.Fixed` of fixed lifts of the chosen parameters. For $x\in X$, write $i_x$
for `iLevi (s.D (s.project x)) s.E`. The outer scalar `s.weight` of
`LeviSeries.unprimed` is omitted here.

An `ArchimedeanExpansion` gives a finite set $V$ of places as an index type,
finite sets $L_x$ of splitting indices and $R_v$ of intermediate local indices,
and complex orbital terms $S_{x,l,v}$. `StableSplitting.factor` uses `descentE`
on the four supplied subspaces of a finite-dimensional real inner product space
and three subgroups of a common group. Thus $e_{x,l}$ is zero off the
complementarity condition and otherwise uses the Euclidean factor divided by
the relative central index. The input `value` represents the expression after
stable splitting by VI.4.2(i), as on p. 716,

$$\sum_{x\in X} i_x \sum_{l\in L_x} e_{x,l} \prod_{v\in V} S_{x,l,v}.$$

For each $x,l,v$ one assumes convergence of the **sum** over $r_v\in R_v$
of the local terms $b_{x,l,v}(n,r_v)$ to $S_{x,l,v}$, as in VI.6.9 (4)–(5).
A phase $p_{x,v}$ continuous at zero with value one there models the gluing
character on the chosen ray (p. 718). At a finite place one can use a singleton
$R_v$, the constant local term and phase one. To use common index sets for
different lifts or splitting indices, absent terms can be extended by zero.
The first conclusion is convergence to `value` of `approximant`, the sum

$$\sum_{x\in X}i_x\sum_{r\in\prod_v R_v}\sum_{l\in L_x} e_{x,l}
  \prod_v\bigl(p_{x,v}(1/n)b_{x,l,v}(n,r_v)\bigr).$$

For each family $r$, the parameter label is the coset of $x$ modulo the
intersection of the supplied local centres inside `torusFixed s.θ`. For a
coset $t$, `auxiliary` is the sum over lifts with this label and over $l$,
with weights $i_x e_{x,l}$, applied to any array of complex evaluations.
This is the grouping in (6) and the formula for $J$ on p. 719.

The second conclusion assumes `RegularReduction` eventually for each $r$
and each represented coset. This supplies a complex test space, vectors
$\varphi_{x,l}$ and a linear form $\delta$ giving the displayed translated
products on this fibre. A set of regular linear forms detects vanishing
for $\delta$ on the test space, and the auxiliary sum evaluated with each
regular form is zero. These hypotheses model the test function calculation
(3), locality and the application of VI.6.8 on p. 716. Then `approximant`
is eventually zero and `value` vanishes.

The statement leaves the geometric realizations of the indices, the stable
splitting formula, the construction and local approximation of the translated
distributions, locality and the regular vanishing theorem as inputs.
