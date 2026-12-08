# Absolute convergence of covering Eisenstein series

For connected reductive data over a number field, fix a finite central
covering \(\pi:E\to G(\mathbb A_F)\) and compatible rational and
unipotent lifts. Let \(\phi\) be invariant under
\(\iota_U(U(\mathbb A_F))\,\sigma(M(F))\) and have moderate growth
through \(\pi\) for the norm of the given matrix representation.
`coverEisensteinAbsoluteConvergence` proves that there is a regularity
threshold \(R\) such that, on each compact set of covering arguments
and each compact set of \(R\)-regular parameters in linear coordinates,
the Eisenstein terms have a common summable majorant on
\(P(F)\backslash G(F)\).

For \(g\in G(\mathbb A_F)\), take the supremum of \(|\phi|\) over the
fiber \(\pi^{-1}(g)\). Surjectivity makes the fiber nonempty and the
moderate growth bound bounds the supremum by the same weight. Left
translation by the inducing subgroup identifies the fibers over \(g\)
and \(\pi(x)g\) for each element \(x\) of that subgroup, and preserves
\(|\phi|\). The projection of the inducing subgroup is
\(U(\mathbb A_F)M(F)\), since the given lifts project to the respective
subgroups.

The resulting invariant function on \(G(\mathbb A_F)\) satisfies the
hypotheses of the linear projective-height majorant theorem
`IsIwasawaCompact.exists_summable_eisenstein_majorant_of_projectiveRepresentatives`.
Chevalley's line stabilizer and polynomially bounded rational
representatives give the required projective data. A compact set of
covering arguments has compact image under \(\pi\), and the height twist
is defined through \(\pi\), so the linear majorant also bounds the
covering terms. This gives the covering convergence estimate associated
with Bernstein–Lapid, *On the meromorphic continuation of Eisenstein
series*, §2.2, p. 191, around (2.1).
