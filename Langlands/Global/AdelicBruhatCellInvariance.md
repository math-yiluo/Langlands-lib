# Left invariance of the actual Bruhat cell integral

`StandardBruhatConstantTermData.BruhatCellInvarianceStatement` concerns
standard Bruhat cells over a number field, with a compact subgroup giving
Iwasawa coverage for the standard minimal parabolic. For a continuous
function on the inducing parabolic quotient and every complex inducing
parameter, `intertwiningValue` is left invariant under the adelic radical
and rational Levi of the target intersection parabolic. The function
uses the total Bochner integral, whose value at an argument with a
nonintegrable integrand is zero.

The source intersection's constant term is invariant under its
parabolic quotient subgroup by `constantTerm_continuous_and_invariant`.
The two intersection-inclusion identities of the standard Bruhat
piece identify the original cell integral with the one for the
standard source and target morphisms. For the latter the normalized
intertwining operator is left invariant by
`intertwiningOperator_leftInvariant`, applied with the actual Weyl
Levi conjugation. The target height twist retains this invariance.
Twisting back by the transported parameter gives the raw cell
integral used in the relative sum.

The relative sum evaluates this function at rational representatives
of \(Q_w(F) \backslash Q(F)\). In the convergence range of Bernstein–Lapid's
equation (6.17), it is the target-twisted intertwining integral in the
constant-term expansion.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of
  Eisenstein series*, J. Amer. Math. Soc. 37 (2024), 187–234,
  §2.2 and Lemma 6.10, equation (6.17), pp. 208–209.
