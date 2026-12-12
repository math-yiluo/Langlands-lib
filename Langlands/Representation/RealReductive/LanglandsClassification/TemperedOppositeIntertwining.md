# Scalar opposite intertwining in the open Langlands chamber

`temperedOppositeIntertwining` proves `TemperedOppositeIntertwiningStatement`
at universes `u`, `v`, `w`. For an inner-type real reductive group, open-chamber
Langlands data \((P,\sigma,\nu)\), and a Haar measure \(\mu\) on the opposite
unipotent radical \(\overline N\), it constructs a nonzero intertwiner \(J\)
between the canonical Harish-Chandra modules of the two normalized
inductions. The smooth representatives \(F\) of \(x\) and \(F'\) of \(Jx\)
satisfy
\[
\langle z,F'(g)\rangle
=\int_{\overline N}\langle z,F(g\bar n)\rangle\,d\mu(\bar n)
\]
for every \(g\in G\) and every \(K\cap M\)-finite inducing vector \(z\), with
absolute convergence.

The proof applies `temperedOppositeIntertwining_of_inputs`.
`oppositeRadicalConjugation` computes the change of Haar measure under
conjugation on \(\overline N\), which gives the covariance of the opposite
integral in the right-covariant normalized induction. The open-chamber
weight is integrable by `oppositeRadicalXiIntegrable` and gives a uniform
majorant on compact sets of left translates by
`oppositeRadicalXiMajorantReduction`. This majorant and tempered
matrix-coefficient decay give absolute convergence of the scalar pairings
used to represent the integral on compact types.

`normalizedInductionSmoothComparison` gives the smooth representatives for
the two inductions. The construction in `TemperedOppositeLie` represents
the scalar functional by a vector and uses left translation to give the
formula at \(g\). Its compatibility with the compact group and Lie algebra
actions gives the intertwining property. The majorant also supplies
`temperedOppositeNonvanishingReduction` with absolute convergence for the
nonvanishing argument. That proof multiplies a section with a nonzero value
at the identity by a finite compact-picture multiplier so that a scalar
integral at the identity is nonzero. The formula at \(g=1\) then forces
\(J\ne 0\). The construction takes the given Haar measure as a parameter.

Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), IV.3.6 and
IV.4.2–4.4, printed pp. 83–84, give the tempered coefficient bound,
absolute convergence and the intertwining and nonvanishing properties.
Wallach, *Real Reductive Groups I* (1988), §§5.3.1–5.3.4, printed
pp. 144–146, gives the construction by scalar pairings at the identity
and translation. Inversion of the group argument puts the source formula
in the right-covariant convention. The pairing here is linear in its
second argument.
