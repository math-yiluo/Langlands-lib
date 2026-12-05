# Unramified twists and Weyl pullbacks of genuine inducing data

This module proves that Weyl pullback and unramified twisting of the
genuine inducing data of Kazhdan–Patterson §I.2 commute up to a
permutation of the parameters:
\[
 (P_z)^{g}=(P^{g})_{z\circ w^{-1}},
\]
where \(g\) lifts the permutation matrix of \(w\), \(P^{g}\) is the
pullback `KPPrincipalSeriesCharacter.weylTwist` along conjugation by
\(g\) (module `Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeyl`),
and \(P_z\) is the unramified twist
`KPPrincipalSeriesCharacter.unramifiedTwist` by the parameters
\(z\in(\mathbb C^\times)^r\) (module
`Langlands.Covering.KazhdanPatterson.KPUnramifiedTwist`). In Kazhdan and
Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.2,
pp. 61–66) this is the action of the Weyl group on unramified
quasicharacters of the covered torus, \(\omega\mapsto{}^{w}\omega\),
written in the coordinates \(z\): the operator \(I_w\) for the twisted
datum \(P_z\) lands in the principal series of \((P^{g})_{z\circ w^{-1}}\).

## Torus coordinates

The private lemma `kpTorusCoordinates_torusPermutationConj`: for \(x\) in the covered
diagonal torus, the diagonal coordinates of \(g^{-1}xg\) are those of
\(x\) permuted by \(w\): the \(i\)-th coordinate of \(g^{-1}xg\) is the
\(w(i)\)-th coordinate of \(x\). The proof projects to
\(\mathrm{GL}_r(F)\), where \(g\) becomes the permutation matrix of
\(w\), and uses `GeneralLinear.permutation_mul_diagonalUnits`
(module `Langlands.Group.GL.UpperBruhatCells`):
\(\mathrm{perm}(w)\,\mathrm{diag}(d)=\mathrm{diag}(d\circ w^{-1})\,\mathrm{perm}(w)\).
It then compares diagonal entries.

## The unramified character

The private lemma `kpUnramifiedTorusCharacter_torusPermutationConj`: the unramified torus
character \(\chi_z(t)=\prod_i z_i^{\operatorname{ord}(t_i)}\) composed
with conjugation by \(g\) is \(\chi_{z\circ w^{-1}}\). This follows from
the previous lemma and reindexing the product by \(w\)
(`Equiv.prod_comp`).

## Commutation

`KPPrincipalSeriesCharacter.unramifiedTwist_weylTwist`: the two inducing
data have the same maximal commutative subgroup, the preimage of the
original one under conjugation by \(g\). On this subgroup both
characters are the pulled-back genuine character times an unramified
factor, and the factors agree by the previous lemma. A private extension
principle, that inducing data with equal subgroups and equal characters
are equal, concludes.
