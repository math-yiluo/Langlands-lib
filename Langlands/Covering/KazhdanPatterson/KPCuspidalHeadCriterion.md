# Cuspidality and the order of the scalar character

`kpCuspidalHeadCriterion` proves `KPCuspidalHeadCriterionStatement`, the two
cuspidality implications of Zou, *Local metaplectic correspondence and applications*,
Proposition 3.16 (1), **assuming** `KPHeadMaximalJacquetLiftStatement` and
`AllFieldBZ.SegmentHeadSquareIntegrableStatement`. Only the nonvanishing formula
of the first hypothesis and the scalar character formula of the second are used.

Let $R$ be the rank of the base, $m$ the length, and $s$ the order of the
restriction of the scalar character of the base to $\mu_n$. Scalar characters
of an irreducible representation agree by evaluation on a nonzero vector. Thus
the given triviality on $\mu_n$ for the head and the scalar character formula
give $s\mid m$ by `scalarOrder_dvd_iff`.

`exists_scalarOrder_cut_iff` shows that there is a cut $0<l<mR$ with $R\mid l$
and $s\mid l/R$ precisely when $s\ne m$. Indeed if $s=m$ then $l/R$ would be a
positive multiple of $m$ smaller than $m$. If $s\ne m$, the cut $sR$ works
because $s$ divides the positive integer $m$.

For a quasicuspidal lift, admissibility is part of `IsKPCharacterLift`. Hence
`essentiallySquareIntegrableModuloCenter_of_isKPQuasicuspidal` applies. The
Jacquet nonvanishing formula at a cut as above would contradict quasicuspidality,
so $s=m$. Conversely for an essentially square-integrable lift with $s=m$, the
same formula shows that every proper two-block Jacquet module vanishes.
`isKPQuasicuspidal_of_subsingleton_ofPair` gives quasicuspidality.
