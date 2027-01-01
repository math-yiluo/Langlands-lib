# Entry multiplier indexed by permutation inversions

In the complete linear flag case the root products in the normalization
of AGIKMS, arXiv:2410.13504v3, §1.7 and the reduction of §§2.1–2.3
can be expressed using ordered pairs of matrix indices. This module
derives that expression for the detected spectrum of the smooth model.

For a permutation \(p\), a pair \(i<j\) contributes precisely when
\(p(j)<p(i)\). Indeed `LinearDirections.positive` tests membership in
the positive system at any permutation. To check that positive pairs
give distinct directions, suppose \((i,j)\) and \((k,l)\) give the
same direction. Swapping \(i,j\) must also reverse \(k,l\). Hence
\([k,l]\subseteq[i,j]\). Swapping \(k,l\) gives the reverse inclusion.
Coverage of the directions now proves `prod_crossings`, a reindexing
in any commutative monoid.

Let \(q_{ij}\) be the vector volume scale of the ray of \((i,j)\)
in the chosen source frame. Let \(L_{ij}\) and \(H_{ij}\) be its
spectral blocks and axis. `inversionMultiplier` has value
\[
   \prod_{\substack{i<j\\p(j)<p(i)}}
      q_{ij}\,\operatorname{pinned}_{L_{ij}}(z(H_{ij})).
\]
`entryCorrection_eq` reindexes the volume product. Under the real
trace condition on the crossed rays, `entryMultiplier_eq` first
uses the ground product comparison, then reindexes the pinned
factors and distributes the volume product. In particular the
empty inversion set contributes one.

For a positioned operator and a detected spectrum,
`inversion_value_iff` identifies the regular value of any matching
integral data. It assumes irreducibility and unitarity on the zero
Levi, a nonzero volume scale and transport of the entry frame by the
lift. The integral uses the target entry volume. The formula leaves
the individual axes, weights and vector scales in terms of the spectrum.
