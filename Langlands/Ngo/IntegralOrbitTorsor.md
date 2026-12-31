# Integral conjugacy and the Picard torsor criterion

`Langlands.Ngo.IntegralOrbitTorsorStatement` is a group-theoretic reduction of
the simple transitivity used in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§3.3, 3.7.2 and 8.5.8. It applies to the actual Lie cosets in
`OrdinaryCosetMass`, over any valued extension \(L/F\) in the statement.

Write \(x\) for the marked Lie point over \(L\), \(U\) for the integral
subgroup of \(G(L)\) and \(V\) for the integral Lie test. Let \(c\) identify
\(J(L)\) with the stabilizer of \(x\). An integral model \(M\) of \(J\)
gives \(N=M(\mathcal O_L)\) inside \(J(L)\). Assume the marked point is
integral over \(F\) and an action of \(J(L)/N\) and a bijection of the
coset locus satisfy `CosetLaws` for the given field automorphism.

The statement says that exactly one Picard class carries any given Lie
coset to any other if and only if both of the following hold.

* `ReductiveLieOrbit.IntegralStabilizer` says that \(c(j)\in U\) exactly
  when \(j\in N\).
* `ReductiveLieOrbit.HasIntegralOrbit` says that whenever
  \(g^{-1}x\in V\), some \(b\in U\) satisfies \(g^{-1}x=b^{-1}x\).

The two conditions come from the stabilizer and image of the orbit map
at \(1U\). The criterion uses only the action part of `CosetLaws`. It
does not assume a bound on the discriminant order or establish either
integral condition from such a bound.
