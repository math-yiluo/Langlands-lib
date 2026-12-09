# Counting composition factors with a prescribed property

For a finite-length smooth representation \(A\) of a topological group \(G\) and a predicate
\(Q\) on isomorphism classes of irreducible smooth representations, `SmoothRep.ClassCount.count Q A`
is the number of composition factors of \(A\), counted with multiplicity, whose class satisfies
\(Q\). It is defined from the composition-factor function `compositionFactors` of the
finite-length Grothendieck group.

## Definitions

- `classPred P hP`: an isomorphism-invariant property `P` of smooth representations, read on
  isomorphism classes of irreducible representations (`classPred_irreducibleIsoClass`: at the class
  of an irreducible \(X\) it is `P X`).
- `count Q A`: the sum of the multiplicities of the classes satisfying `Q`.

## Properties

- Basic: `count_eq_sum_of_subset`, `count_nonneg`, `count_eq_of_iso` (isomorphism invariance),
  `count_irreducible` (an irreducible \(X\) has count \(1\) or \(0\) according as `Q` holds of its
  class), `count_mono` (monotone in the predicate), `count_split` (\(Q = (Q\wedge R)\sqcup(Q\wedge\neg
  R)\)).
- Exactness: `count_shortExact` (additive on short exact sequences), `count_sub_add_quotient`
  (subrepresentation plus quotient), `count_le_of_injective`, `count_le_of_surjective`,
  `count_le_of_isSubquotient`, with the coefficient forms `coeff_le_of_injective`,
  `coeff_le_of_surjective` and `count_le_of_coeff_le`.
- Positivity: `one_le_count_of_isSubquotient` (an irreducible subquotient whose class satisfies `Q`
  contributes), `count_eq_zero_of_subsingleton`, `nontrivial_of_one_le_count`,
  `count_eq_zero_of_forall` (the count vanishes when no irreducible subquotient has a class
  satisfying `Q`).
- Filtrations and length: `count_of_filtration` (a filtration whose graded pieces are zero or
  irreducible computes the count), `count_true_eq_of_repLength` (the total count
  `count (fun _ => True) A` is the length `repLength` of \(A\)), and
  `isIrreducible_of_count_le_one` (a nonzero finite-length representation with total count at most
  one is irreducible).

These are the elementary bookkeeping facts of the Grothendieck group of finite-length
representations (Bernstein and Zelevinsky); the module records them for predicates on classes, as
they are used to count the words of Jacquet modules.
