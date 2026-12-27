# The norm on finite-level reductive divisor classes

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.8, p. 57, uses the norm-zero part of
the degree-zero divisors with values in \(\pi_1(G/Z)\), modulo the
augmentation relations for \(\pi_1(G)\). At a splitting level the
relations have norm zero. `Index.classNorm` therefore descends the norm
to the quotient, and its kernel implements this finite-level condition.

`reductive_inner_injective` applies injectivity on algebraic fundamental
groups for central isogenies. `reductive_common_multiple` gives a
nonzero integer \(m\) annihilating the cokernel. Choose a maximal torus
of \(G/Z\) and an exponent \(n>0\) for the scheme kernel of \(q\).
`CentralIsogeny.PowerLift` lifts the inclusion composed with multiplication
by \(m=2n\) to \(G\). Every class of \(\pi_1(G/Z)\) has a representative
in the cocharacter lattice of this torus. Functoriality and the formula
for multiplication on the lattice exhibit a preimage of its \(m\)-fold
multiple.

`Index.ker_classNorm_le_torsion` takes a divisor representative and
applies `Index.torsion_of_norm_zero` when each coefficient has a nonzero
multiple in the inner group. `Index.reductive_ker_le_torsion` specializes
this inclusion using the common multiple. The converse in
`Index.torsion_le_ker_classNorm` assumes torsion-free coefficients,
as in the torus case.
