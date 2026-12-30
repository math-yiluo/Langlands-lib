# Excluding exceptional maximal primed classes

`classComparison` proves `ClassComparisonStatement` for one stable
input $\delta$ with the reduction data `D`. It gives the missing primed
root and the equality

$$
 \rho^{\tilde G,\mathcal E}_J(\mathbf M',\delta)
 = \rho^{\tilde G}_J(\operatorname{transfert}(\delta))
$$

for $J\ne G$, where $G$ denotes the greatest ambient lattice class in
Lean. If no parameter is exceptional, the proof also applies to $J=G$.

The source is C. Mœglin and J.-L. Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1 (2016), III.7.4(i), printed pp. 402–404,
through the conclusion for nonmaximal classes at the top of p. 404,
and III.7.5(i), printed p. 405. The latter uses the variant with a system
of functions $B$ and no exceptional cases. The argument by translation
for the exceptional maximal class on p. 404 lies outside this theorem.
The source ID is `moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.

## Normalization

As in II.3.8, printed pp. 293–294, the equality is in `R.Ambient J`,
the tensor product over $\mathbb C$ of the logarithmic germ space
`rationalU F N R.S R.n J` with the ordinary geometric fibre modulo the
kernel of induction `orbitalAnn p R.r`. Haar measures are fixed compatibly.
The ordinary orbital weights include their signs. The logarithms use the
residue-normalized absolute value, and germ equality allows Haar-null
exceptions near one. Both root sets use numerators for the same positive
denominator $N$. Classes are integral spans of these numerators.

In `rhoEndoscopicJ` the summand for $(i,J')$ pulls the germ back along
the split torus map and transfers the stable quotient factor to the
ordinary quotient. It has the center-index weight `matrixEndoscopicFactor`
for the elliptic parameter $i$. The identity case uses the separate
convention on p. 294.

## The missing root

A pair $(i,J')$ in `R.Slots J` satisfies $P(J')=J$ for the integral
pullback $P=$ `integralPull X.M`, by the filter defining `R.above`.
Suppose $i$ is exceptional and satisfies `R.CoversRoots i`. This coverage
is the root lattice input for the maximal-class assertion on p. 403.
If $J'$ contained every primed root, `Submodule.span_le` and
`Submodule.map_mono` would give

$$
 R.S \subseteq P(\operatorname{span}_{\mathbb Z}(R.S'\,i))
 \subseteq P(J')=J.
$$

Since $G$ contains every ambient root, `le_of_mem_classes` gives
$J\le G$. Applied to $G$ with the displayed containment it gives $G\le J$.
This contradicts $J\ne G$, so some primed root lies outside $J'$.
Under the other alternative, exceptionality of $i$ itself is impossible.
The local lemma `misses` proves this implication before the case split.

## Comparing the tensors

* **Identity.** For the quasi-split inner identity datum, `rhoIdentityJ`
  inserts the top $\sigma_J$ in the ordinary quotient. By `rhoIdentityJ_eq`
  the nonidentity summands cancel the corrections in the stable recursion.
  The recursion uses the same orbital basis, weights and restriction as
  `O.rho`. The equation `T.transfer` identifies its input after forgetting
  stability with `X.fibre δ`.
* **Induced distribution.** `InducedCase.compare_rho` uses $N>0$,
  `ProperComparison` and `StableInduction J` at the given class. The
  parallel induction formulas of II.3.10 and II.3.12 reduce equality to
  the supplied comparisons on proper Levi spaces, as on p. 402.
* **Centralizer descent.** For each contributing pair the nonstandard
  comparison hypothesis asks for a proof that exceptionality implies a
  missing primed root. The `covers` field supplies coverage whenever the
  parameter is exceptional, so `misses` proves exactly this implication.
  Thus `CentralizerReduction.compare_rho` applies the comparison at every
  pair and the given ordinary comparison to the descent of III.7.1.
  If there are no exceptional parameters, the implication holds for every
  pair even above $G$.
