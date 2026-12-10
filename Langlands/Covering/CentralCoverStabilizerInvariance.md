# Left invariance of covering stabilizer integrals

The stabilizer integral for a rational Bruhat representative \(w\) integrates
over \((V(F)\cap wP(F)w^{-1})\backslash V(\mathbb A)\), where \(V\) is the
unipotent radical of \(Q\). Assume the inducing function is left invariant
under the rational lift of \(P(F)\). `coverStabilizerIntegral_radical_mul`
proves left invariance under the lifted \(V(\mathbb A)\) by a
measure-preserving right translation on that quotient.

`coverStabilizerIntegral_rational_mul` handles rational \(\delta\) in
\(Q(F)\cap wP(F)w^{-1}\). Conjugation by \(\delta\) preserves the normalized
Haar measure on \(V(\mathbb A)\) and the rational stabilizer subgroup.
Compatibility of unipotent lifts with conjugation transfers this substitution
to the covering integrand. The remaining translate is the rational lift of
\(w^{-1}\delta w\), so invariance under the lifted \(P(F)\) removes it.
`coverStabilizerInvariance` combines both invariances on the rational subgroup
indexing the outer Bruhat cosets.

The quotient is the one occurring in Bernstein and Lapid,
*On the meromorphic continuation of Eisenstein series*, §6.10,
equation (6.17). [Journal article](https://doi.org/10.1090/jams/1020)
