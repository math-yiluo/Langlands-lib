# Local Cartan bounds off the central nilpotent translates

`SmallerNormalizedCartanBounds` records the induction hypothesis for normalized
Cartan orbital bounds in smaller-dimensional semisimple algebras over the same
nonarchimedean local field of characteristic zero. The field and algebra universes
are independent.

`locally_bounded_normalizedCartanOrbitals_offCentralNilpotent` obtains a local bound
on a fixed Cartan at any point outside the central translates of the nilpotent cone.
Choose the clopen semisimple slice through a conjugate of the parameter. The
transport condition puts every stabilizing unit in the slice algebra. Every element
commuting with the parameter is a scalar multiple of a difference between the
identity and a stabilizing unit, so the entire conjugated Cartan lies in that
algebra. The algebra has strictly smaller dimension.

Apply the smaller-algebra bound and the fixed-measure slice comparison. For the
change of Cartan coordinates, transport ambient Haar, stabilizer Haar and quotient
measure through the chosen unit conjugation. Pull back the test through its inverse.
The quotient change of variables gives equality of orbital values, and conjugation
preserves the discriminant. The bound therefore holds near the original parameter.

The descent is the associative-algebra form of Harish-Chandra, *Admissible invariant
distributions on reductive p-adic groups* (notes by DeBacker and Sally, 1999), §3.3,
Lemma 3.9, pp. 23–24. The normalization comparison follows the semisimple orbital
descent of Robert E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie
algebras*, Clay Mathematics Proceedings 4 (2005), §§17.10–17.11, p. 464.
