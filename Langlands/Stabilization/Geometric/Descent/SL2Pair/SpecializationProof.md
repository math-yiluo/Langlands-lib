# Specialization at a quarter turn paired with a shear: proof

`specialization` proves `SpecializationStatement` from
`Langlands.Stabilization.Geometric.Descent.SL2Pair.Specialization`, the
example of Arthur, *A stable trace formula II. Global descent formulas*,
§1, pp. 11–14, and §2, p. 25, (2.8), for $G=SL_2\times SL_2$ over
$\mathbb Q$ with $c=(J,1)$, $\gamma=(J,u)$ and the model shear $(1,u)$ in
$H=\mathrm{Res}^1_{\mathbb Q(i)/\mathbb Q}\mathbb G_m\times SL_2$. The
statement and its notation ($e$, $\alpha$, $I$, $d_0$ and the weighted sum
$R(b)=\sum_{d\in I} i(x_d)b(d)$) are explained on the
[statement page](Specialization.md).

The proof introduces all hypotheses of the statement and assembles each
conclusion from a lemma of this directory or of
`Langlands.Stabilization.Geometric.Descent`. `DiscriminantStatement` is
used for the admissibility of $e$ and for the descendant levels,
`DescendantLevelsStatement` for the latter. The normalization hypothesis
on the orbital ratios is used for matching and for both sums.

## Geometry

- $\gamma$ is not semisimple in the component: `gamma_not_semisimple`,
  the last conjunct of `JordanStatement` read through
  `Component.semisimple_iff`.
- $c$ is not central in the rational points of the group: the fifth
  conjunct of `JordanStatement` over $\mathbb Q$.
- $c$ is elliptic in the component: `component_elliptic_c`, from
  semisimplicity of the group in `JordanStatement` and the absence of
  central cocharacters of the model in `CentralizerStatement`.
- The model shear is nontrivial: `modelShear_ne_one`; its image under the
  model embedding is the transvection $u\ne 1$.
- The model shear is unipotent in the model component: for each $n$,
  `modelShear_unipotent` at the index type `Fin n`. That lemma pulls a
  representation of the model back to the group along `toSecond`, which
  forgets the first factor and sends $u$ to the model shear, and uses
  unipotence of $u$ from `JordanStatement`.
- The point centralizer of $c$ is represented by the model embedding: the
  fourth conjunct of `CentralizerStatement`.
- The split levels are hyperspecial outside $S$: `splitLevels_outside`.
- The descendant levels at $c$ are hyperspecial outside $S$:
  `descendant_hyperspecial`, which applies `DescendantLevelsStatement` to
  the split levels, using semisimplicity of $c$ from `JordanStatement` and
  the condition of `DiscriminantStatement` that holds because $S$ contains
  the essential places.
- The localized product of $c$ with the image of the model shear is the
  localization of $\gamma$: `modelDescendant_jordan`.

## Labels and distributions

- $D.\mathrm{invariant}(e)\ne 0$ and $E.\mathrm{invariant}(\alpha)\ne 0$:
  `DistributionBasis.invariant_ne_zero` for each basis.
- $e$ is admissible: `gammaIndex_admissible_iff`, under
  `DiscriminantStatement`, with the inclusion
  $\mathrm{essentialPlaces}\subseteq S$. The label $e$ is by definition
  `gammaIndex` for the infinite places supplied by that inclusion, since
  `quarterTurnOrbit` is `gammaOrbit` with those places.
- $e$ is elliptic: `orbital_mem_Γell`. It is extended elliptic for $C$:
  `CoefficientFamilies.extended_of_elliptic` applied to the same
  membership.
- $e$ lies outside `Γunip`: `gammaIndex_notMem_Γunip`.
- $\alpha$ is admissible, elliptic unipotent and extended elliptic
  unipotent for $A$: `modelIndex_admissible`, `modelIndex_mem_ΓellUnip`
  and `modelIndex_mem_ΓEunip`.
- The model is strictly smaller than $G$: `modelStrictlySmaller`.
- A label $a$ of the unipotent basis on the model component satisfies
  `MatchesQuarterTurn` exactly when $a$ is `modelLabel`:
  `matchesQuarterTurn_iff`, under the normalization hypothesis.

## The two sums

Fix a matching label $a$ and functions $b,b_E$ on $I$ whose values at
$d_0$ are the normalized rational orbit sums at $a$ of `A.aEll` and
`A.aEndEll`. `quarterTurnFibre_apply`, applied once with `A.aEll` and $b$
and once with `A.aEndEll` and $b_E$, gives

$$
R(b)=A.\mathrm{aEll}(\alpha),\qquad R(b_E)=A.\mathrm{aEndEll}(\alpha).
$$

That lemma reduces the weighted sum to its value at $d_0$ by
`quarterTurnFibre_finsum` and evaluates the normalized orbit sum at the
matching label by `modelNormalizedOrbit_eq`. These two equalities are
proved before, and independently of, the ambient identities. Each
conditional specialization is then a composition of equalities: if
$C.\mathrm{aEll}(e)=R(b)$ then $C.\mathrm{aEll}(e)=A.\mathrm{aEll}(\alpha)$,
and likewise for `aEndEll` with $b_E$.

## Induction

Let $X$ be a family of elliptic cases containing `modelCase` and suppose
`InductionHypothesis` for $G$ on $X$. `modelIndex_comparison` gives
$A.\mathrm{aEndEll}(\alpha)=A.\mathrm{aEll}(\alpha)$. Combined with the two
evaluations,

$$
R(b_E)=A.\mathrm{aEndEll}(\alpha)=A.\mathrm{aEll}(\alpha)=R(b).
$$

If moreover $C.\mathrm{aEll}(e)=R(b)$ and $C.\mathrm{aEndEll}(e)=R(b_E)$,
then

$$
C.\mathrm{aEndEll}(e)=R(b_E)=R(b)=C.\mathrm{aEll}(e).
$$
