# Linear epsilon maps on the measured source Levi

The construction in §3 of James Arthur, *A stable trace formula III.
Proof of the main theorems*, pp. 28–30 and 37–39, calls for almost
compact orbital functions with prescribed regular values, a compact
modification and evaluation at singular arguments. `SourceCentre` treats
the ordinary and principal stable cases with the same linear construction.

## Orbital classes and evaluation

`orbitals E` uses actual central almost compact tests, the Haar frame
of the Levi, and every regular point of the Levi. An orbital form on a
test is the row of `E` on its height slice. The quotient therefore uses
the ordinary rows for `H.ordinary` and sums over stable classes for
`H.stable R`. The prescribed weighted integrals play no role in the
definition of the quotient.

For a distribution annihilating the common kernel of the compact rows,
`component` evaluates one height slice of a representative. This descends
to orbital classes since cutting by height multiplies every regular row by
an indicator. `pairing` sums these evaluations over heights using the
finite-support sum. `row_geometric` places each row in the geometric
space using its occupied parameter fibre, and `pairing_row` recovers
regular evaluation since only the height of the point can contribute.
`ext_regular` uses separation on the compact slices to deduce equality
of almost compact classes from equality on the common regular locus.

## Compact correction and extension

Write \(I(\delta,f)\) for the prescribed linear family and \(\theta(f)\)
for the supplied almost compact correction. The hypotheses of
`exists_epsilon` are translation compatibility, separation by common
regular rows, a section of the central height translations, local compact
germ representatives (`Germs`), the compact parameter bound
`SectionBound` on the section for the **sum** of the two rows, and
central equivariance on the invariant common regular set. Here invariant
means preserved under translations by the chosen central subgroup.

1. `compact_for_test` applies `Evaluations.glue` on common regular
   points with height in the section. Equivariance of both summands
   permits `realize_compact` to realize the sum everywhere on the common
   regular locus, by a test compact modulo the centre.
2. `compact_linear` splits the linear map from such compact tests to
   their common regular rows on its image. This makes a simultaneous
   linear choice \(k(f)\).
3. `exists_epsilon` subtracts \(\theta(f)\) from the included compact
   test. The resulting class \(\epsilon(f)\) is uniquely determined by
   the prescribed common regular values, and
   \(\epsilon(f)+[\theta(f)]=[k(f)]\). The last step applies
   `Evaluations.extend` to the difference. It proves finite height
   support of the pairing and equality with \(I(\delta,f)\) for every
   geometric distribution in the row dual.

`Evaluations.ordinary_germs` and `Evaluations.stable_germs` in
`LocalSourceInterpolation` give applications of the germ hypothesis to
the weighted defect and the principal stable integral on unstable tests
under the expansion and induction hypotheses there. The linear
construction takes the test domain and the support and character laws
as inputs. It does not assert vanishing of proper constant terms.
