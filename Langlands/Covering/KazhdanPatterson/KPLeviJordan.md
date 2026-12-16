# Recovering semisimple parts from powers in a Levi

Let $x=(x_j)$ lie in the Levi of a block shape $B$ over a field $F$ of
characteristic zero. Write $s$ for its blockwise semisimple part. Assume every
$x_j$ is primary, $n>0$, $F$ contains a primitive $n$-th root of unity, and
`KPMezoAssumptionOne n r c` holds.

* `KPPrimaryLevi.exists_aligned_jordan` supplies a single tuple $a$ of scalar
  $n$-th roots of unity, normalized to one at a specified block, such that both
  $ax$ and $as$ are polynomials in their respective powers. The powers are
  $x^n$ and $s^n$. Hence `KPLeviClass.IsAligned.commute_map_iff` gives the two
  ambient centralizer equalities, also after extension of scalars.
* `KPPrimaryLevi.commute_semisimple_pow_iff` identifies the centralizers of $s$
  and $s^n$ in the Levi over $F$. Here no scalar translation is needed since
  each semisimple part belongs to the corresponding primary algebra.

These are the centralizer comparisons of Mezo, *Comparisons of general linear
groups and their metaplectic coverings II*, §3, Lemma 3.1, pp. 529–530,
under the primary block hypothesis used in its proof.

The argument starts over a perfect field. The matrix semisimple part $S$ of
$X$ belongs to $F[X]$. In that commutative algebra the nilpotence of $X-S$
implies that of $p(X)-p(S)$ for any polynomial $p$. Also $p(S)$ is semisimple
and commutes with $p(X)$. Uniqueness of the additive Jordan decomposition
therefore gives `matrixSemisimplePart_aeval`. If $X$ is a unit, its semisimple
part is a unit by the commuting nilpotent perturbation lemma. This defines
`kpSemisimplePart` and its blockwise version `kpLeviSemisimple`. Specializing
the polynomial identity to powers and scalar products gives the corresponding
compatibilities in the group.

Apply the recovery polynomial for $ax$ to each block using `levi_aeval_block`.
Taking semisimple parts preserves those polynomial identities.
`levi_aeval_of_block` reassembles them by applying the block diagonal algebra
map and reindexing. The result is the same recovery polynomial for $as$.
