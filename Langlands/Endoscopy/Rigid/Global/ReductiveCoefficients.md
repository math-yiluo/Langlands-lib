# Coefficients for the reductive cocharacter functor

In Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.8, pp. 57–58, the two coefficient groups
are the geometric cocharacters of \(T/Z\) and \(T\), each modulo the
cocharacters of the simply connected derived torus. The canonical
comparisons between maximal tori are built into the Library's algebraic
fundamental groups. `reductiveCoefficients hX` takes
\(\pi_1(G/Z)\) with its Galois action and the image of
\(\pi_1(G)\to\pi_1(G/Z)\) as the distinguished subgroup.

`reductiveCoefficientMap` applies functoriality of these groups to a
commuting square. `torusToReductiveCoefficients` uses the whole-torus
comparison to map a torus pair into a reductive pair. Equivariance and
preservation of the distinguished subgroup follow from the corresponding
equivariance and square identities in `ReductiveLattice` and
`ReductiveLatticeMap`. The action factors through a finite level by
splitting the maximal torus in the chosen presentation, as used in
`exists_reductive_splitting_index`.

`reductiveCoefficients_full` compares generators of the two presentations
of \(I\pi_1(G)\) inside \(\pi_1(G/Z)\). Passing to torsion gives
`reductiveObstructionEquiv`, which identifies the obstruction group
with \((\pi_1(G/Z)/I\pi_1(G))_{\mathrm{tor}}\), the rightmost term of
Theorem 3.8.1. The local norm kernels and the norm condition on divisors
are separate from this computation.
