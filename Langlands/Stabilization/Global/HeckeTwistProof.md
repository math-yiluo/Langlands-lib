# Proof of coefficient and trace transport under weighted pullback

`heckeTwist` proves [HeckeTwistStatement](HeckeTwist.md): given the two
component statements of [HeckeComponent](HeckeComponent.md) and a spectral
transport `R : T.Spectral C C' t` for the weighted pullback `T`, the three
conclusions of `Spectral.Agrees` hold. The statement page gives the source
in Arthur's work, a lemma on twisting the discrete coefficients by a
character. The argument below only combines the hypotheses of `Spectral`
with the component statements; it does not follow Arthur's proof.

## Conjugate operators

`Conjugate.trace_eq` records that if \(U\) is trace class and
\(V = e\,U\,e^{-1}\) for a linear isometric equivalence \(e\), then
\(\operatorname{tr} V = \operatorname{tr} U\). This is
`operatorTrace_isometryConj`; the trace class condition is the first
component of `Conjugate`.

## The coefficients

For a single pair of matched inducing terms \(D, D'\) and classes
\(\pi, \pi'\) with `Term D D' π π'`, `Term.coefficient_eq` shows
\(c_{D'}(\pi') = c_D(\pi)\) for the coefficients `TraceTerm.coefficient`.
If \(\pi\) is the class of an isotypic part \(j\) of \(D\), the first clause
of `Term` makes \(\pi'\) the class of a part \(k\) of \(D'\). By
`coefficient_classOf` both coefficients are the traces of the multiplicity
operators of these parts, and the second clause of `Term` says that these
operators are conjugate, so the traces agree. Otherwise neither class occurs,
and both coefficients vanish by `coefficient_zero`.

`Spectral.aDisc_classes` proves the first conclusion, `coefficients`. The
discrete coefficient `DiscreteData.aDisc` is the weighted sum
\(\sum_i w_i\, c_{D_i}(\pi)\) of `TraceFamily.coefficient`. Reindexing the
sum for the second family along `R.index` (`Fintype.sum_equiv`), the weights
agree by `R.weight` and the coefficients agree termwise by
`Term.coefficient_eq` applied to `R.terms`.

## The supports

`Spectral.exists_supportEquiv` proves the second conclusion. By
`DiscreteComponent.mem_support`, an element of the support at radius \(t\) is
an element of the fibre (radius and central character) with nonzero discrete
coefficient. The bijection `R.classes` of fibres preserves the discrete
coefficient by `Spectral.aDisc_classes`, so it and its inverse map nonzero
coefficients to nonzero coefficients. This gives an explicit equivalence
\(e\) of the supports whose underlying classes are those of `R.classes`; the
compatibility condition holds by definition once the fibre element is
identified with the support element by `Subtype.ext`.

## The invariant distributions

`Spectral.invariant_comp` proves the third conclusion. For a test \(f\),
`R.operators` supplies estimated norm-one lifts \(g\) of the restriction of
\(f\) and \(g'\) of the restriction of the pullback of \(f\), with conjugate
integrated actions on every fibre class with nonzero coefficient. The
`OnComponent` clause of the first component statement, applied to \(C\),
\(f\) and \(g\), gives
\[
  \sum_{\pi \in \operatorname{supp}_t(C)} a(\pi)\,\Theta_\pi(g) = I_C(f),
\]
and the clause of the second component statement, applied to \(C'\), the
pullback of \(f\) and \(g'\), gives the analogous sum over the support of
\(C'\) with value \(I_{C'}(T f)\), both as unconditional sums (`HasSum`).
Composing the second sum with \(e\) (`Equiv.hasSum_iff`), each term
\(a'(e\pi)\,\Theta_{e\pi}(g')\) equals \(a(\pi)\,\Theta_\pi(g)\): the
coefficients agree by `Spectral.aDisc_classes`, and the characters are the
traces of the conjugate integrated actions, which agree by
`Conjugate.trace_eq`. Both sums thus have the same terms, and uniqueness of
sums in \(\mathbb{C}\) (`HasSum.unique`) gives \(I_{C'}(T f) = I_C(f)\).

The main theorem `heckeTwist` assembles the three conclusions.
