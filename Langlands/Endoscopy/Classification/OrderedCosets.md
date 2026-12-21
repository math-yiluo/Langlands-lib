# Coset comparisons for ordered Jacquet lifts

`PacketTable.Transfers.OrderedCosetsStatement` reduces the orbital and
compact-average conditions of [ordered lifting](OrderedLifting.md) and
[ordered deep translation](OrderedDeep.md) to a test on normalized cosets.
This is an internal test formulation motivated by the large powers in
Hiraga, *On functoriality of Zelevinski involutions*, Theorem 5.6,
pp. 1641–1642. It assumes the simultaneous finite expansion in
[DeepCosets](../../Representation/Jacquet/DeepCosets.md).

## Tests

For a cut with Levi $M$ in the acting group $H$, let $K$ be the compact
open subgroup provided by a deep level for $f$ and central element $b$.
Write $E_J(y)$ for the density obtained by pushing the mass-one indicator
of $J$ along $k\mapsto ky$, with respect to the chosen Haar measure.
`baseCoset` and `liftedCoset` use respectively
$$
  B(m)=E_{K\cap M}(m),\qquad
  F_n(m)=\delta_U(b^n m)^{-1/2} E_K(b^n m).
$$
The second test is extended by zero to the packet group. The pushforward
includes the right translation density of the relevant group. The first
uses the Levi measure and the second the restricted group measure.

## Conditions on the orbital rows

Fix an ambient cut $p$. Choose a central element $b$ on the source, central
pairs $(d_z,e_z)$ on the target Levis, units $\chi_z$ and finite coefficient
families $c_{z,n,\delta}(\gamma)$ on the Levi parameters. These data are
independent of the tests. On the source $b$ must lie in the identity
component. For each supported test $f$ one needs a level with $K$ in the
identity component and compact Levi level. For each $m$ with $f(m)\ne0$
one requires, eventually in $n$ and for every ambient parameter $\delta$,
$$
  O_\delta(F_n(m))=\sum_z \chi_z^n\sum_\gamma c_{z,n,\delta}(\gamma)
     O_{p,z,\gamma}(B(m)).
$$
Here $O$ denotes the weighted source orbital row. For each $z$ and each
pair of Levi tests there must be two levels with compact Levi levels.
For each pair of points where the respective tests are nonzero the ordered
product rows $S$ must satisfy, eventually for all $\delta$,
$$
  S_\delta(F^+_n(m)\otimes F^-_n(l))=\sum_\gamma c_{z,n,\delta}(\gamma)
      S_{p,z,\gamma}(B^+(m)\otimes B^-(l)).
$$
Neither threshold has to be uniform in the coset representatives.

Under `CosetDescent` the conclusion gives one family of lifts satisfying
both `Orbital` and `CompactAverages`. The scalar $\chi_z^n$ belongs on
the product lift, so the common coefficients of the two orbital expansions
are $\chi_z^n c_{z,n,\delta}(\gamma)$. The finite expansion uses the same
representatives before and after translating. A product test can be expanded
as a finite sum of tensors, with levels chosen separately for each tensor.
The criterion concerns the existence of lifts at a single cut. It does
not assert the orbital identities for an arbitrary choice of levels.
