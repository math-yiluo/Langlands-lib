# Proof of the two changes of variables for the intertwiner

The theorem `Langlands.Endoscopy.SU21.jacobian F E` proves
`Langlands.Endoscopy.SU21.JacobianStatement F E` (see [Jacobian](Jacobian.md)) in the
universes of the statement. These are the two measure changes on printed p. 61 of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §2.7, in the proof of
Proposition 2.7.4. The Lean proof computes both Jacobians directly from the way Haar
measures scale under multiplication, conjugation and inversion.

Notation: $q=|\cdot|_E$ is the residue-normalized absolute value of $E$, $r=|2|_E^{1/2}$,
$E_0$ is the trace-zero line `TraceZero F E`, $d^\times x=dx/|x|_E$ is
`TateRecovery.multiplicativeMeasure dx`, $z=1+y$ is `shiftUnit y`, and
$X=-2/\overline{xz}$ is `substUnit x y`. The maps are $S(x,y)=(x,x\bar x y/2)$
(`scalePair`) and $T(x,y)=S(X,y)$ (`substPair`). Inside the proof the measurable
structure on $E^\times$ is the Borel one, as in the statement. None of the steps divides
by $2$ in the residue field, so residue characteristic two is covered.

## Auxiliary facts on $F$, $E$ and $E_0$

- `algebraMap_norm`: in the separable quadratic extension, $N(x)=\bar x x$ in $E$.
  It is computed as the product over the two automorphisms of $E/F$.
- `abs_conjugation`: $|\bar x|_E=|x|_E$, because $|N y|_F=|y|_E$
  (`BaseChange.TwistedLocalDescent.residueNormalizedAbsoluteValue_norm`) and
  $N\bar x=N x$.
- `absF_two`: $|2|_F=|2|_E^{1/2}$. This follows from $|N(2)|_F=|2|_E$ and $N(2)=2^2$
  because $[E:F]=2$. No assumption on the residue characteristic is needed.
- `absF_half_norm`: $|N(x)/2|_F=|x|_E/|2|_E^{1/2}$.
- `traceZero_topology`: $E_0$ is locally compact and second countable. A nonzero
  $\delta\in E_0$ (from `exists_ne_zero_add_conjugation_eq_zero`) gives the
  topological additive isomorphism `lineMapEquiv δ : F ≃ₜ+ E₀`, $t\mapsto t\delta$.
- `units_topology`: $E^\times$ is locally compact and second countable.
- `addHaar_singleton_zero`: every additive Haar measure on $E$ gives $\{0\}$ measure
  zero. Multiplication by a uniformizer $\varpi$ fixes $\{0\}$ and scales Haar measure
  by $|\varpi|_E^{-1}=\#k_E\neq 1$ (`BaseChange.map_mul_residueAbsolute`). Since
  $\{0\}$ is compact, its measure is finite, so it is $0$.

## The line scaling

`map_scaleLine`: for $x\in E^\times$ the map $y\mapsto x\bar x y/2$ on $E_0$ multiplies
any additive Haar measure $dy$ by $|2|_E^{1/2}/|x|_E$:
$$
 (y\mapsto x\bar x y/2)_*\,dy=\frac{|2|_E^{1/2}}{|x|_E}\,dy .
$$
Transport $dy$ to $F$ along `lineMapEquiv δ`. There the map becomes multiplication by
$a=N(x)/2\in F^\times$, because $x\bar x/2\cdot t\delta=a t\delta$. That multiplication
scales Haar measure by $|a|_F^{-1}$ (`BaseChange.map_mul_residueAbsolute`), and
$|a|_F^{-1}=|2|_E^{1/2}/|x|_E$ by `absF_half_norm`.

## Haar measure on $E^\times$

The measure $d^\times x$ is a Haar measure (`TateRecovery.multiplicativeHaar`). It is
regular because $E^\times$ is second countable and locally compact. It is therefore
also invariant under inversion, since $E^\times$ is commutative.

- `map_barUnit`: conjugation of $E^\times$ preserves every regular Haar measure. As a
  topological group automorphism (`conjUnits`) it has a modulus $c>0$
  (`mulEquivHaarChar`). Since conjugation is an involution, $c\cdot c=1$, so $c=1$.
- `map_substUnit`: for fixed $y$, the map $x\mapsto -2/\overline{xz}$ preserves every
  regular Haar measure on $E^\times$. It is the composite
  $$
   x\mapsto \bar x\mapsto \bar z\,\bar x\mapsto (\bar z\bar x)^{-1}\mapsto -2\,(\bar z\bar x)^{-1},
  $$
  of conjugation, a left translation, inversion and a left translation. Each of these
  preserves the measure.
- `abs_substUnit`: $|X|_E=|2|_E/|xz|_E$. This uses `abs_conjugation`.

## Measurability

`continuous_scaleLine` and `continuous_substUnit` show that $(x,y)\mapsto x\bar x y/2$ and
$(x,y)\mapsto X$ are continuous. `continuous_substUnit` also uses the continuity of
`shiftUnit`, through the embedding $E^\times\to E$, and of conjugation. Hence
`measurable_scalePair` and `measurable_substPair` hold for the Borel structures. The
products are Borel because all factors are second countable.

## Three measure-theoretic lemmas

These are stated for arbitrary measurable spaces $X$, $Y$.

- `map_skew`: for σ-finite $\mu$ on $X$ and $\nu$ on $Y$, a measurable $g$ and a
  measurable finite $c:X\to[0,\infty]$ with $(y\mapsto g(x,y))_*\nu=c(x)\,\nu$ for
  every $x$, we have $(x,y)\mapsto(x,g(x,y))$ pushing $\mu\otimes\nu$ to
  $(c\,\mu)\otimes\nu$. Both sides are compared on rectangles with `Measure.prod_eq`.
- `map_fiberwise_eq`: if $(x\mapsto h(x,y))_*\mu=\mu$ for every $y$, then
  $(x,y)\mapsto(h(x,y),y)$ preserves $\mu\otimes\nu$. This is also checked on
  rectangles, by integrating in the second variable.
- `map_withDensity_comp`: $\Phi_*\bigl((f\circ\Phi)\,\mu\bigr)=f\,\Phi_*\mu$.

## The first identity (`scale_identity`)

Write $S=(\mathrm{val}\times\mathrm{id})\circ G$ with $G(x,y)=(x,x\bar x y/2)$. Put
$f_1(x)=r^{-1}q(x)^2$. Then:

1. The density depends only on $x$, so
   $(d^\times x\otimes dy)$ with density $f_1$ is $(f_1\,d^\times x)\otimes dy$
   (`prod_withDensity_left`).
2. By `map_skew` and `map_scaleLine`, $G$ pushes this to
   $(c\,f_1\,d^\times x)\otimes dy$ with $c(x)=r/q(x)$.
3. By definition $d^\times x=q(x)^{-1}\,\mathrm{val}^*dx$, where $\mathrm{val}^*dx$ is
   `dx.comap Units.val`. The total density is
   $q(x)^{-1}\cdot r^{-1}q(x)^2\cdot r\,q(x)^{-1}=1$. So the measure is
   $(\mathrm{val}^*dx)\otimes dy$.
4. `Measure.map_prod_map` and `MeasurableEmbedding.map_comap` give
   $(\mathrm{val}\times\mathrm{id})_*\bigl((\mathrm{val}^*dx)\otimes dy\bigr)
   =dx|_{E^\times}\otimes dy$, where $dx|_{E^\times}$ is the restriction of $dx$ to the
   range of `Units.val`. This uses that `Units.val` is an open embedding
   (`IsOpenUnits.isOpenEmbedding_unitsVal`), hence a measurable embedding.
5. $dx|_{E^\times}=dx$, since $dx\{0\}=0$ (`addHaar_singleton_zero`).

## The second identity (`subst_identity`)

Let $\Phi(x,y)=(X,y)$, so that $T=S\circ\Phi$. With $D(x,y)=r^{-1}q(x)^2$, the density of
the statement is $D\circ\Phi$:
$$
 r^{-1}q(X)^2=r^{-1}\frac{q(2)^2}{q(xz)^2}=r^{-1}\frac{r^4}{q(xz)^2}=\frac{r^3}{q(xz)^2},
$$
by `abs_substUnit` and $q(2)=r^2$. Then
$$
 T_*\bigl((D\circ\Phi)\,d^\times x\,dy\bigr)
 =S_*\Phi_*\bigl((D\circ\Phi)\,d^\times x\,dy\bigr)
 =S_*\bigl(D\,\Phi_*(d^\times x\,dy)\bigr)
 =S_*\bigl(D\,d^\times x\,dy\bigr)=dx\,dy .
$$
These steps use `Measure.map_map`, `map_withDensity_comp`, then `map_fiberwise_eq` with
`map_substUnit`, and finally the first identity.

## The theorem

`jacobian` introduces $dx$ and $dy$, fixes the Borel structure on $E^\times$ that the
statement uses, and assembles the two measurability results and the two identities.
