# Proof of the measure properties of the square root density

`Langlands.Endoscopy.Weighted.Unramified.raoDensityStatement` proves
[`RaoDensityStatement`](RaoDensity.md). It is the pair of the theorems
`raoDilation`, which proves `RaoDilationStatement`, and `raoSectionData`,
which proves `RaoSectionDataStatement`. The proof uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

Notation is that of the statement page. $F$ is a nonarchimedean local
field with the norm $\|\cdot\|$ of `LocalGalois.localNormedField` and the
Borel σ-algebra, $|\cdot|_F$ is `residueNormalizedAbsoluteValue`, $q$ is
the residue cardinality, $X=F^\iota$ carries the sup norm, and
$$ d(x)=1_O(x)\sqrt{|P(x)|_F},\qquad \nu=d\,dx . $$

## Two facts on the absolute value

1. If $\|x\|\le\|y\|$ then $|x|_F\le|y|_F$ (`absValue_le_of_norm_le`).
   Both are increasing functions of the valuation:
   `LocalGalois.localNormedField_le` compares the norm with the valuation,
   and $|\cdot|_F$ is the valuation followed by the order isomorphism
   `valueGroupWithZeroIsoInt` onto $\mathbb Z$ written multiplicatively
   with a zero adjoined, and the strictly increasing map
   `WithZeroMulInt.toNNReal`.
2. $|\cdot|_F$ is continuous on $F$
   (`Plancherel.continuous_residueNormalizedAbsoluteValue`). With the
   continuity of polynomial evaluation, $x\mapsto|P(x)|_F$ is continuous
   on $X$ (`continuous_absEval`).

## Infinite total mass

Let $\iota$ be nonempty, $\|a\|>1$ and $aO\subseteq O$. The route is the
countable union of the statement page. A direct proof that the Haar
scaling factor of $a$ exceeds one replaces the annular pieces.

**Lines.** For $x\in X$ put
$p_x=P\bigl((C(x_i)\,T)_i\bigr)\in F[T]$, so that $P(s\,x)=p_x(s)$ for
all $s\in F$ (`eval_smul`, by induction on $P$). Suppose $P(x)\ne0$. If
$\deg p_x>0$ then $\|p_x(a^n)\|\to\infty$ by `Polynomial.tendsto_norm_atTop`,
since $\|a^n\|=\|a\|^n\to\infty$. So eventually $\|p_x(a^n)\|\ge1$ and,
by fact 1, $|P(a^nx)|_F\ge1$. Otherwise $p_x$ is the constant $P(x)$ and
$|P(a^nx)|_F=|P(x)|_F>0$. In both cases there are $N,k\in\mathbb N$ with
$|P(a^nx)|_F\ge 1/(k+1)$ for all $n\ge N$ (`eventually_lower_bound`).
Homogeneity of $P$ is not used.

**A uniform piece.** Put
$$E_{N,k}=\{x\in O:\ |P(a^nx)|_F\ge 1/(k+1)\ \text{for all } n\ge N\}.$$
It is measurable: $O$ is open, and the other condition is a countable
intersection of closed sets by fact 2. The union of the $E_{N,k}$
contains $U=\{x\in O: P(x)\ne0\}$, which is open and nonempty, so
$dx(U)>0$. Countable subadditivity gives $N,k$ with $dx(E_{N,k})>0$.
Write $E=E_{N,k}$.

**Haar scaling.** Let $u=a$ as a unit of $F$ and let $c$ be Mathlib's
`distribHaarChar` of $u$ acting on $X$. Then $dx(u\cdot S)=c\,dx(S)$ for
every $S\subseteq X$ (`distribHaarChar_mul`). It applies because $dx$ is
regular, $X$ being metrizable and σ-compact. Since `distribHaarChar` is a
homomorphism, $dx(u^n\cdot S)=c^n\,dx(S)$. The lemma
`one_lt_distribHaarChar` proves $c>1$. Let $B$ be the closed unit ball of
$X$. Then $u\cdot B$ is the closed ball of radius $\|a\|$
(`smul_closedBall'`). The norm of $F$ is ultrametric
(`LocalGalois.localNormedField_ultrametric`), hence so is the sup norm,
and closed balls of positive radius are open. So
$D=\overline{B}(0,\|a\|)\setminus B$ is open. It contains the constant
vector $(a,\dots,a)$ of norm $\|a\|>1$, so $dx(D)>0$. As $B$ is compact,
$dx(B)<\infty$. If $c\le1$ then
$$dx(B)+dx(D)=dx(u\cdot B)=c\,dx(B)\le dx(B),$$
a contradiction.

**Lower bound.** Let $n\ge N$. Each point of $u^n\cdot E=a^nE$ has the
form $a^nx$ with $x\in E$. It lies in $O$ by iterating $aO\subseteq O$.
At it, $d\ge\sqrt{1/(k+1)}$. The set $a^nE$ is measurable as the preimage
of $E$ under a continuous map. Hence
$$\nu(X)\ \ge\ \nu(a^nE)\ \ge\ \int_{a^nE}d\,dx\ \ge\
\sqrt{1/(k+1)}\;dx(E)\;c^n .$$
The constant $\sqrt{1/(k+1)}\,dx(E)$ is nonzero and $c^n\to\infty$, so
$\nu(X)=\infty$ (`dilation_mass`).

## Section data

The theorem `raoSectionData` applies the lemma `sectionData` to the
unfolded conclusions.

- *Measurability.* $d$ is the indicator of the open set $O$ times the
  continuous function $x\mapsto\sqrt{|P(x)|_F}$ (fact 2).
- *Countable range.* By `residueNormalizedAbsoluteValue_of_ne_zero`, each
  value of $d$ is $0$ or $\sqrt{q^m}$ for some $m\in\mathbb Z$.
- *σ-finiteness.* $d$ is the extended real value of a real function, and
  $dx$ is σ-finite. Mathlib's instance `SigmaFinite.withDensity_ofReal`
  applies.
- *Concentration on $O$.* By `ae_withDensity_iff`, it suffices that
  $d(x)\ne0$ implies $x\in O$. This holds since $d$ vanishes off $O$.
- *Restriction to a compact $T$.* $T$ is closed, hence measurable, and
  `restrict_withDensity` applies.
- *Total mass.* $(dx\otimes\tau)(X\times F^\kappa)=dx(X)\,\tau(F^\kappa)$.
  In dimension zero $d$ is the constant $\tau(F^\kappa)$, so
  $\nu(X)=\tau(F^\kappa)\,dx(X)$. In positive dimension $\nu(X)=\infty$
  by the previous section. Moreover $dx(X)=\tau(F^\kappa)=\infty$: both
  spaces are nonzero normed spaces over $F$, hence noncompact
  (`NormedSpace.noncompactSpace`), and an additive Haar measure on a
  noncompact locally compact group has infinite total mass
  (`measure_univ_of_isAddLeftInvariant`).
- *Compact volumes.* In dimension zero $\kappa$ is empty, so $F^\kappa$ is
  a point. Then $K=F^\kappa$ is compact and $d(x)=\tau(K)$ for all $x$,
  which gives the second alternative. In positive dimension the continuous
  function $\sqrt{|P|_F}$ is bounded on $T$ by some $M$, so $d\le M$ on
  $T$. The closed balls $\overline{B}(0,n)$ of $F^\kappa$ are compact,
  since $F$ is proper. They increase to $F^\kappa$, so their measures
  tend to $\tau(F^\kappa)=\infty$. Some $K=\overline{B}(0,n)$ thus has
  $\tau(K)>M$. Finally $F^\kappa$ has no isolated points
  (`Module.punctured_nhds_neBot`), so singletons are $\tau$-null by
  Mathlib's instance for Haar measures. This gives the first alternative.
