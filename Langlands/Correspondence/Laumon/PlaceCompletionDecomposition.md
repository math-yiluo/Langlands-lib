# The decomposition group from dense restriction

`exists_place_completion_galois` compares the absolute Galois group of a complete
nonarchimedean field \(F\) with the decomposition group at a prime \(Q\) over its
dense subfield \(K\). The theorem takes an embedding of the separable closure
\(\Omega\) of \(K\) into the separable closure \(L\) of \(F\), centered at \(Q\).
It also takes a nonzero base element of valuation less than one.

The image of \(\Omega\) generates \(L\) over \(F\) by
`adjoin_separableClosure_of_denseRange`. Thus restriction is injective.
Restriction is continuous for the Krull topologies, so its image is compact
and closed. The automorphisms in this image stabilize \(Q\) by invariance of
the spectral valuation under \(F\)-automorphisms.

The fixed field of this image consists of those elements of \(\Omega\) whose
images lie in \(F\), by the infinite Galois correspondence. To prove that the
stabilizer of \(Q\) fixes each such element, use
`exists_mul_eq_of_valuation_le_one` to show that the stabilizer preserves the
valuation ring. Approximate the image of an element by \(K\) within each power
of the norm of the given small base element. The stabilizer fixes both the
approximation and that base element, so preservation of the valuation ring
gives the same bound after applying an automorphism. The ultrametric inequality
then forces equality. The infinite Galois correspondence identifies the closed
restriction image with the stabilizer.

The theorem gives restriction as a continuous multiplicative equivalence onto
the automorphisms over the fixed field of the stabilizer. Continuity for this
codomain follows by testing its finite-generator Krull neighborhoods. The
inverse is continuous by compactness and Hausdorffness. The embedding carries
the fixed field into \(F\), and its image there is dense because it contains \(K\).

This gives the absolute analogue of the finite decomposition group comparison
in Serre, *Local Fields*, II §3, Corollary 4. The proof uses approximation and
the infinite Galois correspondence to identify the closed image.
