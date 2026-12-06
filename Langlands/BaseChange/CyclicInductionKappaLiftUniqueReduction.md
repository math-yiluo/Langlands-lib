# κ-lift uniqueness from locally integrable characters

`cyclicInductionKappaLiftUniqueFromLocalIntegrability` proves
`CyclicInductionKappaLiftUniqueReductionStatement`. The proof uses the arbitrary-ramification
regular transfer theorem of Henniart–Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192, Theorem 3.8(i), to recover
the Corollary to Proposition 3.11 from the named assumptions on character functions.

For chosen Haar measures, `cyclicInductionRegularTransfer` supplies a test function
on the extension group matching each regularly supported test on the base group.
Apply both lift identities to the same matching pair. The two κ-twisted distributions
are proportional on these tests, with ratio the quotient of the lift constants.

At a regular semisimple element of the base group, intersect a neighborhood on which
the second character is constant with the open regular locus. On tests supported
in this neighborhood, the first distribution has character value the second value
times the ratio. Uniqueness of the local value identifies their pointwise values
up to that ratio. `regularSemisimpleOpenConull` makes the equality hold almost
everywhere, and integrating the character functions gives proportional distributions
on every Schwartz–Bruhat test.

If the representations were inequivalent, their carrier lifts to a common universe
would be inequivalent. Conjugate each intertwiner by its carrier equivalence, preserving
its intertwining equation and its trace distribution. The interpolation theorem
`exists_twistedDistribution_test_values_of_character` then supplies a test with values
\(1\) and \(0\) for the two twisted characters, contradicting proportionality. This is
the all-tests independence step in the argument of Henniart–Herb 3.9, Corollary (ii).
