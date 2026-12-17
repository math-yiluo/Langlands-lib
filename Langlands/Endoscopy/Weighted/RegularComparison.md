# The two regular sums in orbital coordinates

`Langlands.Endoscopy.Weighted.Unramified.RegularSumsStatement` compares
the scalar sums in `RegularSupport` with the two forms in `WeightedForms`
on regular orbital evaluations. It consists of `StableIdentificationStatement`
and `RegularBridgeStatement`.

## Stable subtraction

Fix an index $j$ of the stable orbital quotient. A `StableIdentification`
relates the distribution tower $E$ to a `StableTower` $H$ of scalar
values. The map $n\mapsto y_n$ may identify occurrences. At every node it
matches the proper children by a bijection, preserving the child map and
identifying the rational weight with the reciprocal of the positive center
index in $H$. The input at $y_n$ before subtraction is the finite sum
$$
 J(y_n)=\sum_{x\in P_n}\chi_n(x)^{-1}
     r_n(\operatorname{atCenter}_n(x)(\operatorname{ev}_j)).
$$
Here $r_n$ is the auxiliary ordinary unit form. The disjoint cosets of
volume one indexed by $P_n$ resolve the integrand in the sense of
`Auxiliary.Resolves`. The central sum formula thus identifies $J(y_n)$
with the auxiliary average. The assertion compares the **stable** values
at all nodes, $E.s(n)(\operatorname{ev}_j)=H.\mathrm{stable}(J,y_n)$.
The dimension decreases on each proper child, so the two subtraction
recursions can be compared term by term beginning with the leaves.

## Regular evaluations

`RegularData F` specifies one induced datum in orbital coordinates,
including the finite set of induced elliptic lifts in `EndoscopicLifts`,
the root node for each lift, and `RegularSummands` for every regular $j$.
It requires the stable summands to be the scalar recursion just described.
It also supplies the moving quotient matrix, the subgroup and matching row
hypotheses of `RegularNormalization`, and the ordinary value at each
representative. The transfer is on test quotients. Its transpose is the
map used on distributions. All ordinary weighted values use the unit test
in the chosen Haar frame.

For a family of these data over a characteristic zero nonarchimedean local
field, the first conclusion identifies each form on regular evaluations
with its respective scalar sum. On the endoscopic side the rational
coefficient is the Levi center index divided by the ambient index, with
one term per elliptic lift. On the transferred side there is one component
divisor for each matching rational class. The second conclusion assumes
`RegularData.OnRegular`, the `RegularSupportIdentity` between the two
**scalar** sums for the given family. It gives equality of the two forms
on every indicated regular evaluation. It does not assert this identity
for scalar sums, nor that particular geometric data furnish the required
indexing, transfer and integral identifications.

The comparison is derived from the defining formulas in C. Mœglin and
J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), I.2.4 pp. 34–35 and II.4.1–4 pp. 300–304
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
and J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*
(2009), §§2.7–8 and 3.3–5 pp. 126–128, 137–139
(`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
