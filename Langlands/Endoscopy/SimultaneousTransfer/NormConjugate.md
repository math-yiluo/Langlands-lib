# Rational orbits in two matching loci

`jointConjugate α p q r s` means that a single geometric conjugator
sends $p$ to $r$ and $q$ to $s$ under the right twisted conjugation action.
It relates points in the two rational parts of geometric orbits, before
quotienting by rational conjugation. The construction is derived from the
[geometric norm equations](GeometricNorm.md) and the indexing of the
[matching sums](MatchingRows.md) in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.1.8 pp. 11–12 and I.2.4 pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

Take two regular sources $p,q$ matched to the projections of two rows by
[common conjugators](NormFamily.md). `SameConjugators.move` composes the
source conjugator with a joint geometric conjugator, keeping the two target
equations unchanged. For any geometric $x,y$, equality of the two conjugates
of $p$ means that $xy^{-1}$ is in its geometric centralizer. Equality of
the fixed subgroup functors makes the same test valid for $q$. This proves
`equations`, and applying it after right multiplication of one conjugator
by a rational element gives `conjugation_iff` for transported points.

In characteristic zero, to transport a rational point $r$ in the
geometric orbit of $p$, choose $x$ sending $p$ to $r$. For every Galois
element $\sigma$, the conjugators $x$ and $\sigma(x)$ agree on $p$, hence
on $q$. The conjugate of $q$ is therefore rational. Any other choice of
$x$ has the same value there. This proves `transport` with uniqueness.
With the source group locally of finite type, `exists_locusEquiv` uses
[`NormData.locus_eq_geometric`](RowCohomology.md) for the two nonempty
loci and applies transport in both directions. The resulting bijection
preserves all rational conjugation equations and works for disconnected
full centralizers as well.
