# Cancellation in the second key hypothesis

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.7, printed p. 1240, (1) and the subsequent restriction of
support give the last cancellation in X.3.5, pp. 1164–1165. This
module treats that calculation for a specified finite expansion,
keeping the contributions at infinity as ratios of stable integrals.

## The factors

As in `FiniteEpsilon`, \(V\) denotes the finite places of the level.
`SumData` indexes a finite sum of rational classes. `Localizes`
identifies the downstairs auxiliary point with the scalar extension
of the rational point in an isomorphic twisted chart. The points
at infinity and outside the level are also scalar extensions of this
point. For a term \(j\), write \(a_j\) for its real weight and \(O_j\)
for `OutsideUnits.Class.outside`.

At \(i\in V\), \(c_{ji}\) is the auxiliary evaluation of the Levi
constant term and \(\epsilon_{ji}\) is the multiplier downstairs in
X.3.5 (1). The finite tensor uses the map of VIII.4.4 on its prescribed
domain in the distinguished slot. At each infinite place \(v\),
write \(b_{jv}\) and \(d_{jv}\) for the stable orbital integrals of
the two functions in `Infinite`. These use
`AdelicTwist.Stability.orbital`, the sum over the stable transversal
without a discriminant. The common discriminant cancels in
\(d_{jv}/b_{jv}\). The two functions are continuous with convergent
orbital integrals. Identifying them as the transfers of the constant
term and of the changed factor requires a separate archimedean
comparison.

`expansion` uses \(a_j O_j\prod_v b_{jv}\) on the finite sum of
changes and \(a_j O_j\sum_v d_{jv}\prod_{w\ne v} b_{jw}\) on the
finite tensor of constant terms. This gives the two kinds of summands
in the expansion of \(h_V^f\) of X.7.2, p. 1228.

## Isolation and the conclusion

The tests obey `FiniteEpsilon.Applicable`, with regular support and
two distinct relative cuspidality places witnessed at finite places.
The finite local tests include the exceptional-element restrictions.
The support hypothesis removes a term outside \(T\) by a zero finite
constant factor. A single such zero suffices here because the finite
multipliers are available.

For the chosen \(x\in T\), assume the common product
\(C_j=\prod_v b_{jv}\prod_i c_{ji}=C_x\ne0\) on \(T\).
There the auxiliary representatives are either identical, related by
central translation and geometric conjugacy, or paired by a normalized
transition of data. The infinite factors satisfy the stated cross
multiplication identity. The weights on \(T\) are nonnegative, the
outside volumes equal one almost everywhere for each member, and
\(x\) has positive weight and is integral at every outside place.

Under finite key hypothesis 1, the tensor and covariance laws, and
the stated outside and local volume laws, the finite multipliers and
the infinite ratios agree separately on \(T\). The expansion equals
\[
 \left(\sum_{i\in V}\epsilon_{xi}+
       \sum_{v\mid\infty}\frac{d_{xv}}{b_{xv}}\right)
 C_x \sum_{j\in T} a_j O_j .
\]
The last sum is nonzero. Thus vanishing of the expansion is equivalent
to vanishing of the expression in parentheses. Construction of the
isolating family, identification of its global endoscopic weights and
the trace identity giving vanishing are separate from this criterion.
