# Compactness and functoriality of the pseudo-fundamental group

`Langlands.Endoscopy.Cover.pseudoFundamental` proves
`PseudoFundamentalStatement` for every field and separable closure. This is
Definition 2.1.1 and Fact 2.1.2 in T. Kaletha, *Covers of reductive groups
and functoriality*, §2.1, p. 10 (`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).
The coefficients use inverse precomposition and the normalized Galois
two-cocycles have the discrete topology.

The compact Hausdorff topological group instances follow from Mathlib's
Pontryagin dual of a discrete abelian group. The algebraic fundamental
group maps preserve composition by `algebraicFundamentalGroupFunctor`.
On an identity the same theorem gives the comparison of the chosen
presentation with itself, which `algebraicFundamentalGroupComparison`
identifies with the identity. After these substitutions both functor laws
for the dual maps hold by evaluation. Each map amounts to pulling a
cocycle back by precomposing its character values, then precomposing a
continuous circle character by this pullback.

For a surjection $f:M\to N$, `cocyclePull_injective` proves injectivity
by choosing, for each $n\in N$, a preimage $m$. Evaluating both pulled
back cocycles at $m$ gives equality of their original values at $n$, for
each pair of Galois elements. `discreteDual_surjective` transfers a
circle character through the isomorphism with the image of this injection.
`Langlands.Group.UnitaryCharacterExtension.exists_circle_extension` extends
the resulting character of the image to the full group. Discreteness
ensures continuity, and evaluation proves that the dual map sends this
extension back to the specified character.
