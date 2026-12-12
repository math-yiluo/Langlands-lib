# Unimodularity of regular slice stabilizers

Let $s$ be an element of a central cocycle extension of the unit group of a finite-dimensional algebra over a characteristic-zero field. Write $S$ for the fixed algebra for conjugation by the projection of $s$. For $x\in S$, `kpSliceStabilizer` is the inverse image of the unit centralizer of $x$ under the map from the centralizer of $s$ to $S^\times$.

This subgroup occurs in the comparison of orbital measures for principal slice descent, as in Li, *La formule des traces pour les revêtements de groupes réductifs connexes II*, §4.2, pp. 818–820. The unimodularity argument here is derived from `regularCentralizerStructure` and `pow_eq_of_map_eq_of_central_kernel`.

Suppose $S$ is semisimple, $x$ is regular in $S$, and the coefficient group has exponent dividing a positive integer $n$. The projected stabilizer lies in the commutative centralizer algebra of $x$. Consequently $bab^{-1}$ and $a$ have equal projections for any two stabilizer elements $a,b$. Since the central kernel is killed by $n$, their $n$-th powers agree. Hence $a^n$ is central in the stabilizer.

For the topological assertion, the centralizer of $s$ is a locally compact second-countable topological group with Borel measurable structure, the ambient algebra is a Hausdorff topological ring, and the map to $S^\times$ is continuous. The stabilizer is closed by the commutation equation. Right translation by $a^n$ coincides with left translation, so the modular character is trivial at $a^n$. Its nonnegative value at $a$ therefore equals one. This proves `kpSliceStabilizer_isMulRightInvariant` for every Haar measure on the stabilizer.
