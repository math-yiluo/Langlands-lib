# Compact normalization on ordinary stable classes

`CompactStableDatumStatement` links the centralizer measures in the ordinary comparison of `StableRowContraction` with the automorphism transport of `ClassAdjoint`. The normalization is the one in `ChartRows.NormalizedClasses` and `KernelRows.CompactNormalized`.

Let `Λ` be a direct product geometry over a characteristic-zero nonarchimedean local field and fix an ambient Haar measure on the rational points of its auxiliary group. For every strong index use the rational points in its geometric conjugacy class. There exists an ordinary transfer datum with factor one, representatives for these classes up to rational conjugacy without repetition, and compatible centralizer and quotient measures at the representatives. The centralizer measures assign volume one to the largest compact open subgroup of each centralizer.

There are two consequences for any system of ordinary rows on this group satisfying `NormalizedClasses` at each index.

* Whenever the centralizer of a representative is the stabilizer of a regular semisimple Lie vector, the centralizer measure and the compact-normalized Lie stabilizer measure agree after inclusion into the group.
* If an automorphism $c$ of topological groups satisfies $c(y)=h^{-1}y'h$ on two representatives, then pushing the first centralizer measure forward by $u\mapsto h c(u) h^{-1}$ gives the inclusion of the second measure. The representatives may come from different rows.

The existence assertion concerns the ordinary rows. It makes no assertion that a given twisted transfer matches a particular test for this choice of measures.
