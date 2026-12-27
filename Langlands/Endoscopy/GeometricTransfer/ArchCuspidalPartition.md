# Gluing localized tests with vanishing orbital rows

Mœglin–Waldspurger, vol. 1, I.5.2 (3), pp. 122–123, finish the
real cuspidal germ argument by a finite partition of unity. The stable
comparison in I.5.5 (2), p. 130, uses the same argument. This module
gives a form of that gluing step for subspaces defined by vanishing
orbital evaluations.

Let $C$ satisfy `DefinedByRows`, so that membership is equivalent to
vanishing on a fixed set of regular indices. Write $K_S$ for the germ
kernel and use a [germ partition](ArchGermPartition.md) with pieces
$U_i$ at $S$.

For a test $x\in C$, `insert_rows` realizes the joint germ of its
$i$th selector inside $C$. Take the set of indices on which the selector
agrees with $x$. This belongs to the filter of the chosen piece. Apply
the cutoff at that piece with row multiplier supported in this set.
All zero rows of $x$ stay zero. The difference from $x$ on the test
space is supported away from the chosen piece. At each other piece the
selector eventually vanishes, so on the support of the multiplier $x$
eventually vanishes there too. This argument works even when the
selector itself is not known to preserve $C$.

For a finite partition `sup_germKernel` proves

$$C+K_S=\bigcap_i(C+K_{U_i}).$$

One inclusion uses restriction. For the other, choose representatives
in $C$ on the pieces, apply `insert_rows` and sum. The partition
identity gives the desired joint germ. Also `germKernel_eq_iInf` gives
$K_S=\bigcap_i K_{U_i}$ by injectivity of the partition equivalence.

`localized_rows` applies the first identity to the ambient tests and
the second to each lower space. Each lower space must have its own
partition indexed by the same finite set, so a piece can account for
the entire lower support over a given ambient class. With the comparison
assumed separately at the pieces, commuting intersections proves that
$C+K_S$ is the joint preimage of the lower germ kernels. The argument
allows an arbitrary family of linear restrictions.
