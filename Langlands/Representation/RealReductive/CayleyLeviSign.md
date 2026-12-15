# The Cayley wall sign and the compact Levi sum

Write $q_G=(\dim\mathfrak p_G-\dim\mathfrak a_G)/2$ with natural number division, and similarly for the norm-one Levi $M$. `fullCompactCharacterSum` multiplies the sum of `normalizedCompactCharacterTerm` over distinct linear actions of the full compact normalizer by $(-1)^{q_G}$. Its `finsum` convention gives zero for infinite support. In the application to $M$, `mem_wallLeviActions_iff` identifies the index set with a finite set. The definition alone makes no assertion of realization as a representation character.

Assume inner type, a compact inverse Cayley Cartan, the split part of the original Cartan as parabolic split part, and adjacent positive systems obtained by adding either sign of $\beta$ to $S$, which omits both. Assume the compact coroot generator of $\beta$ equals the inverse Cayley normal. Put $r=\#\mathrm{wallPairedRoots}(S,\beta)$. The parabolic split part is a line by `splitPart_eq_corootSpan_of_compact`. Both groups have compact Cartans, so their central split Lie algebras vanish. `finrank_wall_zeroLevi` and the two dimensions in `ParabolicSymmetricDecomposition` give

$$2\dim\mathfrak n + 2 = 4(r+1),\qquad
\dim\mathfrak p_G-\dim\mathfrak p_M = \dim\mathfrak n+1=2(r+1).$$

Consequently $q_G=q_M+r+1$ and $-(-1)^{q_G}(-1)^r=(-1)^{q_M}$. With connected ambient group, `wallKernelSum_signed` uses `wallKernelSum_eq_actions` and `mem_wallLeviActions_iff` to absorb this sign into the full compact sum on $M$.

`inducedCharacter_eq_adjacent_iff_fullCompact` applies this identity to `inducedCharacter_eq_adjacent_iff` at exponent zero, with the same regular trace and adjacent limit hypotheses. For a chosen wall logarithm with tangent part $u$ and integral half-period coordinate $n$, for all sufficiently small tangent displacements $z$ and all positive ray heights, equality with the adjacent limit sum is equivalent to the normalized inducing character at `wallZeroLeviPoint` equalling the full compact sum at the Levi coordinate of $u+z$ times `wallResidualSign` to power $n$. This equivalence leaves the inducing character identity as a separate condition.
