# The Whittaker data in an ordered regular comparison

`ComparisonFamiliesStatement` tracks the Whittaker data through the
construction in [`TableOrdered`](TableOrdered.md). In the regular
coefficient calculation of AGIKMS, Appendix D.3, pp. 183–188, each
regular index on the product has two factors. A principal test
calculation on each factor can be applied to the product when one knows
which data occur there.

Fix a packet table, a classical packet over a characteristic zero
nonarchimedean local field, a Whittaker datum on it and an ordered
factorization. Use the data and assumptions of `TableOrderedInputs`,
now given individually. These include the following.

* The three table charts identify the groups and measures and give the
  restriction formulas. Their involutions are trivial outside even
  orthogonal type. The source and product groups are nonarchimedean.
* For the same additive character use source and factor germ models,
  with continuous scalar-compatible group actions, and a tensor expansion.
  Require orbital realization on the source, invariant fibers and
  involution symmetries for all three models. Require `AtOrbit` at the
  selected source index and at every factor index for the two specified
  families \(u:R\to\mathcal W_+\) and \(v:S\to\mathcal W_-\) of
  Whittaker data.
* Require Kottwitz compatibility of the Weil data and the normalized
  nilpotent factor at the chosen source index. For every realization of
  the charts require `TensorTests` on the lifted source and joint
  product tests, with the indicated measures and self-dual pairings.

Then there exists a `Comparison` with an equivalence \(e\) from its
regular index type to \(R\times S\). At every index \(r\) its two data
are exactly \(u((e r)_1)\) and \(v((e r)_2)\). The conclusion does not
assert that any of the families are injective.
