# Finite Dieudonné modules

For a perfect field $k$ of characteristic $p$, `FiniteDieudonneModule p k`
has finite length over $W=W(k)$. Frobenius is semilinear for Witt Frobenius
$σ$, Verschiebung for $σ^{-1}$, and $FV=VF=p$. There is no freeness
hypothesis. Morphisms form the additive subgroup of $W$-linear maps commuting
with both operators. Isomorphism means existence of such a linear equivalence.
The quotient by the image of $F$ has $k$-scalars via the zeroth Witt coordinate
because $FV=p$ and $σ$ is surjective.

These are the module conventions of Fontaine, *Groupes p-divisibles sur les
corps locaux*, III §§1.2–1.7, printed pp. 125–131, and Demazure, *Lectures on
p-divisible groups*, III §§5, 7, pp. 62–65, 69. The quotient uses the same
residue field identification as `DieudonneModule.FrobeniusQuotient`.
