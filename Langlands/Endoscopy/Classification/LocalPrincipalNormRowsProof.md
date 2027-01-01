# Proof of the norm class and coefficient formulas for saturated rows

`PrincipalCuts.normRows` proves [NormRowsStatement](LocalPrincipalNormRows.md)
by induction on [RepresentativeClosure](AubertRepresentatives.md). Choose
the target $\delta$ of the initial rational row and keep it through every
change of representatives. In the inverse charts, the invariant `Lists`
records one representative of each rational twisted class in the matching
locus at $\delta$ and one of each rational class in the geometric class of
$\delta$. It also records the coefficient at each source entry $x$,
with rational point $p=C^{-1}(x.\mathrm{point})$,

$$
  R.\mathrm{factor}(x)=d\,\Delta_0(\delta,p).
$$

Here $d$ is `N.twistRoot` and $\Delta_0$ is the extension by zero of the
given transfer factor. The equation is required only at entries of the
source list, which may be empty.

The lemma `move` transports a transversal along a bijection of the indexing
sets, given conjugacy of corresponding entries and membership of all new
entries in the locus. For coverage, reverse the conjugacy and compose it with
a witness of coverage by the old list. For separation, compose on both sides
to obtain a conjugacy of old representatives. `reindex` treats unchanged
points as a special case.

In `lists_base` each bijection is the composite of the two bijections from
mapping finite sets, first from regular points to orbits and then from the
rational chart to the packet chart. The inverse coordinate applied to the
new point recovers the original one. The source transversal comes from
`MatchingData.reps`. For the target, `stable_list` turns membership,
coverage and uniqueness of the given stable representatives into the
corresponding transversal. The factor formula follows from `Row.factor_push`
and [Rational.scalar_eq](AubertMatching.md).

In `Lists.change`, the rational conjugators come from the orbit comparisons
in the row change and the action identities of the inverse coordinates.
On the target, extending a rational conjugacy to the algebraic closure and
composing it with geometric conjugacy keeps the point in the stable class.
On the source, `factor_conj` applies `Factors.law` with auxiliary central
element one and the same target on both sides. For a rational conjugator
$g$, the triviality of the source character gives

$$
  \Delta_0(\delta,g^{-1}p\,\alpha(g))
   = \chi(1)^{-1}\omega(g)\Delta_0(\delta,p)
   = \Delta_0(\delta,p).
$$

By [NormData.extend_ne_zero_iff](../SimultaneousTransfer/MatchingCovariance.md),
the old value is nonzero and hence the new point belongs to the matching
locus. Since `Row.Change.factor` preserves the coefficient at corresponding
entries, the same equality proves the coefficient formula for the new row.

Finally, `Lists.over` uses `M.ordinary.project` to replace the projected
target by $\delta$ in its strong regularity condition and in the norm
relation for every source entry. Together with the geometric conjugacies
on the target list these give [Row.OverNorm](LocalPrincipalNormIncidence.md).
