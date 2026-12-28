# Stability from the central expansion

`stableCentralLaws` proves `StableCentralLaws`, the reduction in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.7.6(ii), pp. 405–406. Throughout, `S.ConstantStable laws` says that the
constant term `L.constant laws` carries the ambient stable kernel into the
Levi stable kernel. The first conclusion uses only this and the stable lifts
`Lifts` of III.7.6(i). The second also uses the induction hypotheses for
`StabilityAssertion P`, and, for every system $B$, the equisingular
expansion `Equisingular`, the regular stability condition `RegularStability`
and the central developments `Developments`.

## The ambient coefficients

Fix a test $f$ in the ambient stable kernel. `lifted_zero` treats one ambient
coefficient $\sigma_J(v)$ of the row. By `Lifts` it is the image under
`stableCoefficient`, which tensors with `stableInclusion`, of an element $q$
of the tensor product of `rationalU` with the stable quotient. Induct on $q$
as a tensor. On a simple tensor $b \otimes x$ the evaluation `evaluate` is the
scalar $(\text{test}\,f)(\text{stableInclusion}\,x)$ times $b$. Write $x$ as the
class of a stable distribution $y$. By the field `pairing` of the chart this
scalar is $y$ applied to the constant term of $f$. The constant term lies in
the Levi stable kernel by `ConstantStable`, and $y$ lies in `stableDual`, the
annihilator of that kernel, so the scalar is zero. Summing over the classes
$J$ gives `top_zero`, which is the first conclusion.

## One stable semisimple fibre

`one_fibre` shows that, for each parameter value $c$, the pushforward
`S.integral B` sends `stableSourceOver` of the fibre of $c$ into the ambient
`stableDual`. Let $\delta$ be such a distribution. The zero distribution is
immediate. Otherwise `input` places $\delta$ in `D.inputs S.levi c`. The
singleton case of `supported_eq_sum`, together with `supported_eq_onSet` and
the preimage identity `D.jordan.preimage` for the Jordan parameter, identifies
support above the fibre with support for the class filter `atClass c`.
`Developments` then supplies a `StableDevelopment` of $\delta$. Fix a test $f$
in the ambient stable kernel and take the representative $g$ given by the field
`expansion` of the development for $f$.

* In `translated_zero`, near the identity and off the walls, the translated fibre
  is an ambient-equisingular stable class by the field `generic`. The
  translation clause of `stableLocalizationLaws` keeps the translated
  distribution in `stableSourceOver` of the translated fibre. The stable
  implication of II.2.10 in `equisingularComparisonLaws`, applied with
  `Equisingular` and `RegularStability`, gives measured stability on that
  class. `sourceStabilityLaws` converts this into membership of the translated
  integral in the ambient `stableDual`, so the translated integral vanishes on
  $f$ off the walls.
* In `middle_zero`, each intermediate term has a coefficient in the stable
  geometric source of a larger Levi whose inputs are selected by $P$. The
  second clause of the induction hypothesis gives `StableWeightedStability`
  there. Since the ambient rows agree, `sourceStabilityLaws` again shows that
  the term vanishes on $f$ for every value of the central parameter.
* `top_zero` kills the ambient term, because the development carries the
  stable lifts.

Substituting these zeros in the germ identity of `expansion` leaves the germ of
$g$ equal to the germ of the constant function with value the original integral
of $\delta$ on $f$.

## Recovering the constant

`constant_zero` shows that this constant $x$ vanishes. Every point satisfying
the strict lower bounds of the power-saving domain lies off all walls, since a
wall character equal to one would violate its bound. Hence the vanishing of
the translated integral off the walls and the equivalence of `expansion` give
the same power saving for $g$ against zero. The germ of $g$ has a
representative in `logSpan`, namely the constant function $x$, so
`germUniqueness` (from `Expansions.RigidityProof`) makes the germ zero. The
constant function $x$ is then zero Haar-almost everywhere near the identity. The
private density lemma `Expansions.dense_near` of `Expansions.RigidityProof`
shows that such a function cannot be everywhere nonzero, so $x = 0$.

## Assembly

The first clause of `stableLocalizationLaws` writes the stable geometric source
`stableSourceGeom M S.levi` as the supremum over $c$ of the subspaces
`stableSourceOver` of the fibres. `one_fibre` places each of them in the inverse
image of the ambient `stableDual` under `S.integral B`, hence also their
supremum. The last clause of `sourceStabilityLaws` turns this inclusion into
`MeasuredStability` with both Haar lines, for every system $B$, which is
`StableWeightedStability S`.
