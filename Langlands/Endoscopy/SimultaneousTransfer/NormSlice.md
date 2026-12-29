# Matching branches from a distinguished centralizer slice

In the transfer identity of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.2.4, pp. 34–35, different rational
classes can contribute to one row. This module derives a support
criterion for all of them from a single distinguished family of matches.
It is an internal step toward the nonarchimedean simultaneous transfer
problem of I.4.11(i), pp. 95–96.

Let \(F\) be a characteristic-zero nonarchimedean local field. Fix a
`LocalMatching`, a locally compact parameter space \(T\) with \(a\in T\),
rows \(d_t\), a choice \(P\) of regular source points indexed by rows,
and a `NormEnumeration` as in [NormBranch](NormBranch.md).
Write \(p_t=P(d_t)\). The enumeration includes the common source and
target conjugators for the diagrams at \(a,t\). Suppose \(p_t\) varies
continuously and \(p_t p_a^{-1}\) belongs to the full twisted centralizer
of \(p_a\) for every \(t\).

For a representative \(j\) of the central row, let \(r_t\) be the track
given by the enumeration. `fixed_conjugator` chooses a geometric conjugator
at \(a\) taking \(p_a\) to \(r_a\). For each \(t\), this conjugator and
the one supplied by joint conjugacy agree in their action on \(p_a\).
The common diagrams imply equality of their actions on \(p_t\).
Consequently the chosen conjugator takes \(p_t\) to \(r_t\) for all \(t\).
Continuity follows by `near_conj` from [StableTransport](StableTransport.md),
which uses the closed embedding on extension of scalars.

If \(x\) transports the pair \(p_a,p_t\), ordinary conjugation by \(x\)
takes \(r_t r_a^{-1}\) to \(p_t p_a^{-1}\) after scalar extension.
`jointConjugate.same` uses this identity in the twisted stabilizer
equation and descends by injectivity of scalar extension. Thus the
full centralizer of \(r_a\) contains \(r_t r_a^{-1}\), hence also
\(r_s r_t^{-1}\) for every \(s,t\). Regularity and `Same.rational`
identify the full centralizers. Applying [RegularOrbit](RegularOrbit.md)
proves joint properness on each track and gives `trackOfSlice`.

`LocalMatching.NormEnumeration.branchOfSlice` now uses `branch` with
these proper maps. It still requires continuity of the regular target
point at \(a\) and relative factor variation at \(a\) along every
transported pair, as defined in [FactorVariation](FactorVariation.md).
