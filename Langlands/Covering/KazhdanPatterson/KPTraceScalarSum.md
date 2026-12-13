# Comparison after summing over rational scalars

The simple trace formula counts rational conjugacy classes. For central averaging it is useful to sum over rational scalars themselves, with possible repetitions of a class. This module derives the change of indexing from `KPTraceScalarOrbits`.

Let $K$ have characteristic zero and contain a primitive $n$th root of unity, with $n,r>0$. Write $A$ for the scalar subgroup `kpTraceCentralScalars`. For a matrix $x$ with $x^n$ regular elliptic, `kpTraceLinearScalarSum` sums $f([ux])$ over $K^\times$, and `kpTraceCoverScalarSum` sums $g([ax^n])$ over $a\in A$. The functions $f,g$ on ordinary conjugacy classes are assumed summable.

`kpTrace_scalar_sums` proves summability of these two series and computes each as a common positive integer times the sum over its orbit. Choose a scalar representative for every orbit point. Multiplying it by the elements of the stabilizer gives a bijection from the orbit times the stabilizer to the scalar group. Summability follows by summing norms over the finite second factor. The orbit calculation and equality of stabilizer cardinalities in `KPTraceScalarOrbits` now give the formulas.

`kpTrace_geometric_sum_of_scalar_sums` assumes $f$ supported on classes of roots of regular elliptic powers and $g$ supported on the image of `kpTraceClassOfParameter`. Group $f$ by the $A$-orbit of the power of its argument and $g$ by the $A$-orbit of its argument. Only orbits of regular elliptic powers can contribute. On each such orbit equality of the two scalar sums implies equality of the grouped sums by cancellation of the common stabilizer size. Summing proves equality of the original series. The identity of scalar sums is a hypothesis here.
