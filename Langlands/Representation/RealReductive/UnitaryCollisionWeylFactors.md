# Weyl factors of unitary collision blocks

Partition each diagonal by the equality of its circle entries. A permutation
preserving those entries restricts to a permutation of each fiber.
`unitaryClusterWeylEquiv` constructs the inverse by joining these fiber
permutations. For the real Weyl stabilizer, each fiber permutation must also
preserve the positive and negative signature coordinates. Restricting to these
two sets gives independent permutations of sizes \(p_C\) and \(m_C-p_C\),
where \(m_C\) is the fiber size and \(p_C\) counts its positive coordinates.

The stabilizer sizes are products over the fibers in all factors. The complex
stabilizer contributes \(m_C!\) on each fiber, and the real stabilizer
contributes \(p_C!(m_C-p_C)!\).
`weylRatio_eq_prod_unitaryClusterWeylRatios` gives their quotient as the
product of the individual ratios. For
`noncompactCollisionCount_eq_sum_unitaryClusterSignature`, each collision is
one positive and one negative coordinate in the same fiber. The positive
coordinate precedes the negative coordinate, so this gives
\(\sum_C p_C(m_C-p_C)\) for the sign exponent in the limit formula.
