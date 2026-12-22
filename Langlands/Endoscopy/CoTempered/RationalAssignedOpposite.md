# Opposite induction with an assigned Levi representation

Let \(K\) be the identity component of index two in \(G\), with a
rational realization `E`. Write \(T\) for the full signed terminal
functor in degree \(|\Delta_K|-t\). A `FullComparison` from \(A\) to
\(X\) records a match of the connected parabolic families, finite length
and rank \(t\) of \(A|_K\), and an isomorphism \(T(A)\simeq X\) of
**full** representations.

The constructions for opposite induction use the connected opposite
induction statement of Appendix B.2 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin
as a hypothesis. They concern the exchanged supports of §B.3 with the
action of §§B.4–B.5. The signed Grothendieck class relation
`IsAubertDual` on the connected Levi supplies an isomorphism to the
chosen dual model by `iso_of_isAubertDual`.

* If the full Levi is contained in \(K\), `insideAssigned` uses
  `insideIso` and induces this isomorphism on the opposite side.
* If the full Levi contains the outside involution, `pairAssigned` uses
  support decompositions on both coefficients. It composes the connected
  opposite induction comparison on the first support with connected
  induction of the isomorphism to the assigned first constituent.
  The outside actions determine the map on the other support. For
  irreducible coefficients with reducible restrictions,
  `restrictionAssigned` constructs both decompositions from nonzero
  proper subrepresentations paired by the connected duality relation.

Only the first induced support needs the ambient rank test. The finite
length test on the first Levi constituent passes through induction.
The construction needs no separate terminal degree on the Levi. The
target has its given full action throughout, so no choice of a sign
on the second constituent is left after the first map is fixed.

`FullComparison.restrict_transport` identifies transport of an arbitrary
full intertwiner through the connected comparison with the restriction
of transport through the signed terminal functor. Both objects must use
the same rank, and the map may mix the supports. Given faithfulness of
the finite-length connected action, `model` uses this comparison for the
specified invertible operator and `fullEndomorphisms` proves the result
for all endomorphisms. `terminal_apply` identifies the comparison on
vectors with the original full isomorphism. These statements do not
assert the analytic proportionality of intertwining operators.
