# Reflecting perverse degrees with a fixed character

In *Le lemme fondamental pour les algèbres de Lie*, p. 114, Proposition 7.2.3 treats the same character in perverse cohomology and in top ordinary cohomology. The argument on pp. 115–116 uses symmetry of the degrees in which a support occurs. The following sufficient condition keeps track of the character in that argument. An equivariant duality alone can exchange a character with its inverse.

Write $c=s+d$ for the centre in the convention of the unshifted direct image. For a complex $A$ on the geometric base, let $\rho_n$ be the action of $\Gamma$ on ${}^pH^n A$. `EquivariantReflection` asks, for every $n<c$, for an isomorphism
$$e_n:{}^pH^n A\longrightarrow {}^pH^{2c-n} A$$
intertwining the two actions. This is the input one would obtain from equivariant relative hard Lefschetz after trivializing twists geometrically. The existence and equivariance of the Lefschetz isomorphisms in an application are separate obligations.

`CharacterSymmetryStatement` assumes `CharacterRealization` for $B$, including the ordinary degree $2d$ condition used by the support theorem. It concludes that the perverse degrees of $B$ are isomorphic across reflection about $c$. Only the perverse parts of the realization are needed for the implication. The group may be any commutative group once these largest character pieces exist. No Frobenius-equivariant trivialization or arithmetic splitting is claimed.
