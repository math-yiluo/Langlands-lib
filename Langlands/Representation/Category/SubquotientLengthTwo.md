# Irreducible subquotients of smooth representations of length at most two

The module `Langlands.Representation.Category.SubquotientLengthTwo` proves elementary facts
about complex smooth representations of a topological group `G`, using the relations
`IsSubrepresentation` and `IsSubquotient` and the length `repLength`.

## Statements

- `SmoothRep.IsSubrepresentation.of_iso_right` transports an embedding along an isomorphism
  of its target.
- `SmoothRep.isSubrepresentation_or_isQuotient_of_isSubquotient`: if `B` is irreducible, `B` is a
  subquotient of `A`, and `repLength A.representation ≤ 2`, then `B` is isomorphic to a
  subrepresentation of `A` (`IsSubrepresentation B A`) or to a quotient of `A`
  (`IsQuotient B A`).
- `SmoothRep.nonempty_iso_of_isSubquotient_of_isIrreducible`: an irreducible subquotient of an
  irreducible smooth representation is isomorphic to it.

These are standard consequences of the additivity of length in short exact sequences (the
Jordan–Hölder theorem); they are used to identify the constituents of a product of two
irreducible representations of length two.

## Proof

Target transport composes the given embedding with the underlying injective intertwiner of the isomorphism.

Write `B` as a quotient `q : C → B` of a subrepresentation `i : C → A`. Three private lemmas
express additivity of `repLength` (from `repLength_eq_add_of_exact`):

- an intertwiner whose kernel has length zero is injective;
- for surjective `q`, the length of `C` is the length of `ker q` plus the length of `B`;
- for injective `i`, the length of `A` is the length of `C` plus the length of `A / i(C)`.

All lengths are finite because `A` has length at most two. Since `B` has length one, either
`ker q` has length zero, so `q` is an isomorphism and `B` embeds in `A` through `i ∘ q⁻¹`; or
`C` has length at least two, hence the quotient `A / i(C)` has length zero, so it is trivial,
`i` is surjective, and `B` is a quotient of `A` through `q ∘ i⁻¹`.

For the second statement, `A` has length one, so `B` is a subrepresentation or a quotient of
`A`. The corresponding nonzero intertwiner between the irreducible representations `B` and `A`
is bijective (`Representation.IsIrreducible.bijective_or_eq_zero`), and `SmoothRep.mkIso` turns
it into an isomorphism.
