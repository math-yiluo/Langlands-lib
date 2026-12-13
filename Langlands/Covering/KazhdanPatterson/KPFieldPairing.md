# The adjusted pairing on a field torus

For `D : KPCommutatorData H` and a finite extension $E/F$, `D.fieldPairing E` evaluates the adjusted commutator on the matrices of multiplication by two units of $E$. The construction uses `Module.finBasis`. A change of basis conjugates both matrices simultaneously, so `fieldPairing_apply` allows any basis indexed by `Fin d`. Multiplication operators commute. The two multiplication laws for the adjusted commutator therefore give a pairing of multiplicative groups, and `fieldPairing_swap` gives skew symmetry.

The formula `restriction_diagonal_pair` comes from applying the block product formula to the restriction of scalars of two diagonal matrices. Each entry acts on its own copy of $E$. The identification of the block indices with `finProdFinEquiv` uses the common block size $[E:F]$.

For a tower $F\subseteq K\subseteq E$, `fieldPairing_norm` gives
$$
 B_E(a,y)=B_K(N_{E/K}(a),y),\qquad a\in E^\times,\ y\in K^\times.
$$
Indeed, after restriction from $K$ to $F$, pairing a matrix over $K$ with a fixed scalar $y$ gives a character. On diagonal matrices the block formula identifies it with the character given by pairing the determinant with $y$ over $K$. Their quotient is trivial by `character_eq_one_of_diagonal`, since the given exponent is invertible in $K$. Apply this to multiplication by $a$ over $K$, using `restrictionEmbedding_eq_multiplicationMatrix` for the tower basis and the determinant definition of the norm. Finally, `fieldPairing_base` uses `scalar_left` and the identity norm to give $B_F(a,y)=H(a,y)^{-1}$.
