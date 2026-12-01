# From the comparison of zeta quotients to the comparison of gamma factors on `Ω`

Module `Langlands.Automorphic.DivisionOutsideComponentsGammaComparisonReduction`. It imports
`Langlands.Automorphic.DivisionOutsideComponentsZetaComparisonStatement` and
`Langlands.LocalField.Normalization.Proof`, and proves

`divisionOutsideComponentsGammaComparison_of_zetaComparison :
  DivisionOutsideComponentsZetaComparisonStatement →
    DivisionOutsideComponentsGammaComparisonStatement`

in the namespace `Langlands.Automorphic.DivisionHeckeClass`. The proposition
`DivisionOutsideComponentsGammaComparisonReductionStatement` states this implication, and
`divisionOutsideComponentsGammaComparisonReduction` proves it. The two propositions are explained
on the pages of `DivisionOutsideComponentsZetaComparisonStatement` and
`DivisionOutsideComponentsGammaComparisonStatement`. The first compares, for any additive Haar
measures at the places of `Ω`, products of local zeta quotients of two members `T` and `T₁`. The
second compares the products of their local gamma factors. The module contains only the
bookkeeping between the two: the local functional equation built into `IsMemberGammaFactor`
identifies each gamma factor with a zeta quotient.

| Declaration | Kind |
| --- | --- |
| `Langlands.RankinSelberg.eventually_atTop_not_mem_of_finite` | theorem |
| `Langlands.RankinSelberg.GammaFunctionalEquation.eventually_eval_eq_div` | theorem |
| `IsMemberGammaFactor.exists_eventually_eval_eq_div` | theorem |
| `exists_placeMeasures_eventually_eval_eq_div` | theorem |
| `divisionOutsideComponentsGammaComparison_of_zetaComparison` | theorem |
| `DivisionOutsideComponentsGammaComparisonReductionStatement` | proposition (`def`) |
| `divisionOutsideComponentsGammaComparisonReduction` | theorem |

The last five lie in the namespace `Langlands.Automorphic.DivisionHeckeClass`.

## Notation

`spectralPoint q s = q^(-s)` and `R.eval (RingHom.id ℂ) x` is the value of the rational function
`R` at `x` (Mathlib's `RatFunc.eval`, the quotient of the values of numerator and denominator).
`GammaFunctionalEquation q 1 0 G R R'` (module
`Langlands.Representation.RankinSelberg.GammaFactor`) says: for every complex `s` at which the
denominators of `R` and `G` do not vanish at `q^(-s)` and that of `R'` does not vanish at
`q^(-(1 − s))`, `R'(q^(-(1 − s))) = G(q^(-s)) R(q^(-s))`. For a finite place `w`,
`q_w = (CompletionPadic.topologicalData w).residueCardinality`.

## The lemmas

* `eventually_atTop_not_mem_of_finite`: a finite set of real numbers is bounded above, so all
  sufficiently large real `t` lie outside it.
* `GammaFunctionalEquation.eventually_eval_eq_div`: let `1 < q`, `R ≠ 0` and
  `GammaFunctionalEquation q 1 0 G R R'`. Then for all large real `t`,
  `G(q^(-t)) = R'(q^(-(1 − t))) / R(q^(-t))`.
  *Proof.* The numerator of `R` is nonzero (Mathlib's `RatFunc.num_ne_zero`), and the
  denominators of `R`, `G` and `R'` are nonzero. By `finite_spectralPoint_roots` and
  `finite_reflected_spectralPoint_roots` (module
  `Langlands.Representation.RankinSelberg.EpsilonFactor`), a nonzero polynomial vanishes at
  `q^(-t)`, or at `q^(-(1 − t))`, for only finitely many real `t`. So for large `t` the
  denominators of `R` and `G` do not vanish at `q^(-t)`, the denominator of `R'` does not vanish
  at `q^(-(1 − t))`, and the numerator of `R` does not vanish at `q^(-t)`. At such `t` the
  functional equation gives `R'(q^(-(1 − t))) = G(q^(-t)) R(q^(-t))` with `R(q^(-t)) ≠ 0`, and
  dividing by `R(q^(-t))` gives the claim.
* `IsMemberGammaFactor.exists_eventually_eval_eq_div`: if
  `IsMemberGammaFactor hG' w ψ n T gam`, there is a measure `meas` on `E_w ⊗[E] A` with
  `IsPlaceAddHaarMeasure w meas` such that, for all rational functions `R ≠ 0` and `R'` with
  `IsMemberZetaPair hG' w ψ n T meas R R'`, `gam(q_w^(-t)) = R'(q_w^(-(1 − t))) / R(q_w^(-t))`
  for all large real `t`.
  *Proof.* `IsMemberGammaFactor` provides the Haar measure `meas` and the gamma functional
  equation `GammaFunctionalEquation q_w 1 0 gam R R'` for the data `Φ`, `f` that
  `IsMemberZetaPair` provides. The previous lemma applies with `1 < q_w`
  (`residueCardinality_gt_one` for `CompletionPadic.topologicalData w`, module
  `Langlands.LocalField.Normalization.Proof`).
* `exists_placeMeasures_eventually_eval_eq_div`: if `gam w` satisfies
  `IsMemberGammaFactor hG' w (ψ w) n T (gam w)` for every `w ∈ Ω`, there is a family
  `meas w` of measures, indexed by all finite places, with `IsPlaceAddHaarMeasure w (meas w)` for
  `w ∈ Ω` and the conclusion of the previous lemma for `meas w` at every `w ∈ Ω`.
  *Proof.* Choose the measure of the previous lemma at each `w ∈ Ω` and take `meas w = 0` for
  `w ∉ Ω`.

## The main theorem

`divisionOutsideComponentsGammaComparison_of_zetaComparison` assumes
`DivisionOutsideComponentsZetaComparisonStatement` and proves
`DivisionOutsideComponentsGammaComparisonStatement`. Take the data of the latter, with members
`T`, `T₁` and nonzero gamma factors `gam w`, `gam₁ w` at the places `w ∈ Ω`.

1. `exists_placeMeasures_eventually_eval_eq_div`, applied to `T`, `gam` and to `T₁`, `gam₁`
   (with `n = r + 1`), gives families of measures `m₀` and `m₁`, Haar measures at the places of
   `Ω`.
2. The zeta comparison, applied to `T`, `T₁`, `m₀` and `m₁`, gives `R w ≠ 0`, `R' w`,
   `R₁ w ≠ 0`, `R₁' w` with `IsMemberZetaPair` at every `w ∈ Ω`, and `c ≠ 0` such that for large
   real `t`
   `∏_{w ∈ Ω} R' w (q_w^(-(1 − t))) / R w (q_w^(-t)) = c · ∏_{w ∈ Ω} R₁' w (q_w^(-(1 − t))) / R₁ w (q_w^(-t))`.
   The theorem uses this `c`.
3. By step 1, for each `w ∈ Ω` and all large `t`,
   `gam w (q_w^(-t)) = R' w (q_w^(-(1 − t))) / R w (q_w^(-t))`, and likewise for `gam₁ w`.
   As `Ω` is finite, these finitely many eventual identities hold simultaneously for all large
   `t` (Mathlib's `Filter.eventually_all_finset`).
4. For `t` large enough for step 2 and step 3, rewriting each factor of both products with
   `Finset.prod_congr` turns the identity of step 2 into
   `∏_{w ∈ Ω} gam w (q_w^(-t)) = c · ∏_{w ∈ Ω} gam₁ w (q_w^(-t))`.

## The reduction proposition

```lean
def DivisionOutsideComponentsGammaComparisonReductionStatement : Prop :=
  DivisionOutsideComponentsZetaComparisonStatement →
    DivisionOutsideComponentsGammaComparisonStatement
```

It states the implication proved by the main theorem.
`divisionOutsideComponentsGammaComparisonReduction` proves it: it is
`divisionOutsideComponentsGammaComparison_of_zetaComparison`. Once
`DivisionOutsideComponentsZetaComparisonStatement` is proved, applying this theorem to that proof
proves `DivisionOutsideComponentsGammaComparisonStatement`.

## Implementation note

The propositions `DivisionOutsideComponentsGammaComparisonStatement` and
`DivisionOutsideComponentsZetaComparisonStatement` are definitions, and in their values Lean
stores the proof of `Module.Free E A` inside `Module.finBasis E A` as a separate auxiliary lemma.
The signatures of `IsMemberGammaFactor`, `IsMemberZetaPair` and of the lemmas of this module
contain that proof written out. The two forms are equal by proof irrelevance. But
`FiniteAlgebraUnits.groupScheme` is an `abbrev`, so unification unfolds the unit group scheme
before comparing the bases, which is very slow. The module therefore makes
`FiniteAlgebraUnits.groupScheme` locally irreducible and declares the affineness and smoothness
instances `FiniteAlgebraUnits.groupScheme_isAffine` and `FiniteAlgebraUnits.groupScheme_smooth`
as local instances, as `Langlands.Automorphic.DivisionHeckeClassCommonLevelAssembly` does.
Type-checking a rewrite motive uses full transparency, which ignores the irreducibility. For this
reason the main theorem does not rewrite hypotheses that contain both forms: the rewriting of the
measure families happens in `exists_placeMeasures_eventually_eval_eq_div`, whose statement
contains only one form.

## Sources

The mathematical content of the comparison lies in the two propositions; see their pages for the
sources (Deligne–Kazhdan–Vignéras 1984, B.1.e; Godement–Jacquet 1972, Theorems 3.3 and 13.8;
Weil, *Basic Number Theory*, Chapter XI, §2). This module adds the elementary passage between the
local functional equation of Godement–Jacquet, Theorem 3.3 (4) (printed p. 31), and the quotient
`γ(q^(-t)) = R'(q^(-(1 − t))) / R(q^(-t))` at large real `t`.

Godement–Jacquet consider the algebra `M` of `m × m` matrices over a central division algebra of
degree `d` over the local field (printed p. 29, where the degree is called `r`). Theorem 3.3 (2)
writes `Z(Φ, s + (n − 1)/2, f) = Ξ(Φ, s, f) L(s, π)` and the analogous identity for `f̌` and the
contragredient `π̃`. Theorem 3.3 (4) states the local functional equation for the normalized
integrals with a sign:

`Ξ(Φ̂, 1 − s, f̌) = (−1)^{m(d−1)} ε(s, π, ψ) Ξ(Φ, s, f)`,

where `Φ̂` is the Fourier transform for the self-dual measure. Multiplying by `L(1 − s, π̃)` gives
`Z(Φ̂, 1 − s + (n − 1)/2, f̌) = γ(s) Z(Φ, s + (n − 1)/2, f)` with

`γ(s) = (−1)^{m(d−1)} ε(s, π, ψ) L(1 − s, π̃) / L(s, π)`.

The sign is `1` when `d = 1` (a matrix algebra over the field) and `−1` for a quaternion division
algebra (`m = 1`, `d = 2`). `IsMemberGammaFactor` takes the gamma factor to be this full
multiplier, sign included, for the additive Haar measure it chooses (see the page of
`Langlands.Automorphic.DivisionMemberGammaFactor`). Its functional equation therefore has scalar
`1`: `R'(q^(-(1 − s))) = γ(q^(-s)) R(q^(-s))`, which is the form this module uses. The sign
depends only on the algebra at the place, so it is the same for the two summands `T` and `T₁` at
a given place of `Ω`.
