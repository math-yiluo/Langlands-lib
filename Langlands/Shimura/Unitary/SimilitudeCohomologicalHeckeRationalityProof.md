# Proof of rational Hecke structures on cohomological finite parts

`similitudeCohomologicalHeckeRationality` proves
`SimilitudeCohomologicalHeckeRationalityStatement D C` for every central
simple unitary datum `D` and every Harris signature chart `C`, in every
rank, with no further hypotheses. The statement is in the module
`SimilitudeCohomologicalHeckeRationalityStatement`: for division data, a
cohomological automorphic representation \(\pi_\infty \otimes \pi_f\) of the
similitude group, and an absolutely irreducible algebraic coefficient
representation \(\rho_0\) over a number field \(K_0 \subseteq \mathbb{C}\),
the fixed vectors \(\pi_f^U\) at every compact open level \(U\) embed into
\(\mathbb{C} \otimes_{K_0} M\) for a finite-dimensional \(K_0\)-vector space
\(M\). The embedding carries the double-coset operators \([U g U]\) to the
scalar extensions of \(K_0\)-linear operators \(T_g\) on \(M\).

## Route

The proof assembles three results of the Library.

1. `exists_rationalHeckeEmbedding_of_automorphicLevelComparison` (module
   `SimilitudeCohomologicalHeckeRationalityReduction`) proves
   `SimilitudeCohomologicalHeckeRationalityReductionStatement`. For a
   scalar embedding \(z\) into the archimedean centralizer that commutes
   with it and acts trivially by the adjoint action, it reduces the
   conclusion at level \(U\) to two hypotheses for every character
   \(\chi\) of the scalars: invariant complements for the fixed-level forms
   of character \(\chi\), and an injective Hecke-compatible map from the
   full-pair relative cohomology `automorphicCharacterLevelCohomology` to
   the scalar extension of a finite-dimensional \(K_0\)-space with
   \(K_0\)-linear operators. Here \(z\) is
   `positiveRealScalarStabilizer C`, with the properties
   `positiveRealScalarStabilizer_commute` and
   `positiveRealScalarStabilizer_ad`.
2. `harrisAutomorphicInvariantComplements` (module
   `HarrisAutomorphicInvariantComplements`) gives the invariant complements
   for division data, at every compact open level and every character of
   the positive real scalars.
3. `exists_rationalLevelComparison` (module `HarrisNormalizedRationalHecke`)
   gives the comparison map for division data and absolutely irreducible
   coefficients.

## Implementation

`exists_rationalLevelComparison` is stated for data of rank \(r + 1\). The
Harris charts satisfy \(1 < n\) (`HarrisSignatureCharts.rank_gt_one`), so
the proof first writes \(n = r + 1\). It then introduces the hypotheses of
the statement and fixes the complex structure `j₀.toAlgebra` on \(K_0\),
as the statement does. It also fixes the instances
`Module.Finite ℚ A` (`finite_rat`) and `IsScalarTower ℚ F A`
(`isScalarTower_rat`), which the modules used require and which hold for
every datum. Admissibility of \(\pi_f\) gives smoothness, its first
component, which the reduction uses. The absolute irreducibility
hypothesis of the statement is the irreducibility of the point
representation of \(\rho_0\) over the algebraic closure of \(K_0\), which
`exists_rationalLevelComparison` assumes.
