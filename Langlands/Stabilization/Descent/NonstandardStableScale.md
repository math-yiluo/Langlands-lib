# Rational rescaling in the global nonstandard comparison

`NonstandardStableScaleStatement` assembles the reduction of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.7, pp. 700–703, in the notation of `NonstandardComparison`.
The scalar \(q\) multiplying the comparison map is a nonzero rational
number that is a unit at all finite places outside \(V\). The coefficient
input of the second group includes all infinite places in \(V\).
After the change of convention on p. 700, the scalar \(b\) of (1)–(6)
is \(q^{-1}\). In particular the argument of the transfer character in
`Scale.Transfers` is \(q^{-1}\).

## Inputs

The ordinary second group occurs at an inner entry of a system of
geometric coefficients. A relation `R` selects pairs of group tests at
each inner entry and class.

* `Scale.Expanded` requires, at each class with a selected pair, one
  compatible system of Levi expansions as in `NonstandardLeviScale`.
  The ambient pinned group and its local realizations must admit the
  indicated isomorphisms. The group tests have an injective linear
  realization, and each selected pair has a test index whose Lie test
  and inverse pullback give the two exponential germs. The two ambient
  blocks must compute the invariant coefficient at the two tests.
* `Scale.Transfers` concerns regular transfer rows for all proper
  endoscopic terms. It requires pairs at the child classes and allows an
  unramified-outside-\(V\) Hecke character in the second row. The
  stable coefficients below each inner entry are assumed stable.
* At the identity class of the second group, `Chart.Paired` requires
  one selected pair of extensions for each product of local Lie tests
  and its pullback. The chart also satisfies the extension and support
  conditions `Chart.GermConditions`.

## Conclusions and scope

The invariant and stable coefficients agree on the two members of each
selected pair. For every choice of local Haar measures on the second
group its stable unipotent evaluation is unchanged on passing to the
pullback, for arbitrary exponential extensions. Given two comparisons
with the same measures, pointwise `Scaled` triples and common regular
dimensions on the second group, equality on matching tests is equivalent
for the two comparisons.

These are conditional conclusions. The geometric expansion, unfolding,
perturbation limits and transfer identities remain inputs. The local
scaled triples are given. In particular the comparison does not assert
existence of a triple for a negative scalar in fixed chambers.
