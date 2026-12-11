# Nested constant terms of covering stabilizer integrals

Suppose \(U\subseteq V\) are unipotent radicals, \(V\) normalizes \(U\), and
both rational quotients are compact. For compatible covering lifts and a
continuous function invariant under the lift of \(V(F)\), the normalized
average over \(V(F)\backslash V(\mathbb A)\) absorbs the inner average over
\(U(F)\backslash U(\mathbb A)\). `coverSubgroupConstantTerm_comp_of_le`
restricts the function to the orbit of the lifted \(V(\mathbb A)\), where
the compact subgroup averaging identity applies to the descended function.

For a rational Weyl representative \(w\), assume that
\(V(F)=(V(F)\cap wP(F)w^{-1})U(F)\). Inclusion induces a bijection of the two
rational stabilizer coset spaces. The inducing section's invariance under
the lifted \(P(F)\) identifies their summands. When the integrals converge
absolutely and the orbit sum is continuous,
`coverStabilizerIntegralTransitivity` unfolds the two stabilizer integrals,
identifies their coset sums, and applies the nested average identity.

This is the stabilizer comparison used for the selected term of the
constant-term expansion in Bernstein and Lapid, *On the meromorphic
continuation of Eisenstein series*, §§6.5 and 6.10.
[Journal article](https://doi.org/10.1090/jams/1020)
