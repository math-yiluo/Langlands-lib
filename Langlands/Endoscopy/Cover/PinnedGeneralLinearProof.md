# A nontrivial pinned realization in semisimple rank one

## Every size

`PinnedGeneralLinear.isPinnedRealization` applies
`IsPinnedWeilSection.isPinnedRealization` (module `PinnedDualRealization`)
to the split general linear group of size \(r\) with any base \(B\) of the
complex root datum. The dual group is `dualGroup F r B W`, the pinned
complex general linear group in its defining representation. The
splitting field is \(F\) itself, so for any group \(W\) with a topology and
continuous homomorphism \(q\colon W\to\operatorname{Aut}_F(F)\) every
\(q(w)\) is the identity, and the section with constant matrix part \(1\)
is a pinned Weil section by `isPinnedWeilSection` (module
`PinnedGeneralLinear`), with the identity isomorphism of pinnings and
Weyl correction \(1\).

## Size two

`PinnedGeneralLinear.rankOne` proves `RankOneStatement` by applying
`rankOne_of_inputs` (module `PinnedGeneralLinear`) to the seven theorems
`PinnedDualGroup.centralizer`, `PinnedDualGroup.roots`,
`PinnedDualGroup.simpleTitsExists`, `PinnedDualGroup.simpleTitsUnique`,
`PinnedDualGroup.braid`, `PinnedDualGroup.continuity` and
`PinnedDualGroup.weilSection`. These are the same inputs as in
`PinnedDualRealization`.

The reduction `rankOne_of_inputs` proves the four conjuncts as follows.

* The pinned realization is `PinnedDualGroup.isPinnedRealization` applied
  to `dualGroup F 2 rankOneBase W` and the trivial section.
* `rankOne_support`: the base has the single simple index `positive`, the
  ordered pair \((0,1)\) of indices in `Fin 2`.
* `rankOne_root_ne_one`: the simple root embedding is injective, so it
  takes \(1\in\mathbb{C}\) to a matrix other than \(1\).
* The pinned realization gives a unique simple Tits element \(m\) for
  `positive` (first part of `HasSimpleTitsLifts`). It is not the identity
  by `PinnedDualGroup.simpleTits_ne_one`: if \(m=1\), the reflection would
  fix every point of the dual torus, because the torus embedding is
  injective. For the simple root \(\alpha\), the point
  \(y\mapsto 2^{\langle\alpha,y\rangle}\) takes the value \(4\) at
  \(\alpha^\vee\), while its reflection takes the value \(1/4\) there.
  Uniqueness among the nonidentity elements follows from uniqueness among
  all simple Tits elements.

Thus the unique simple lift acts nontrivially on the matrix torus.
