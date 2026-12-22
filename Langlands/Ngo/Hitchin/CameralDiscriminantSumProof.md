# Summing the local Lie dimensions

`cameralDiscriminantSum` proves `CameralDiscriminantSumStatement`.
It combines the local calculation of Ngô §§3.7–3.8 with the normalization
expression of Corollary 4.9.4 to give the discriminant and conductor sum
in Proposition 4.9.5.

Pulling the regular parameter back to the given geometric point makes
the regular open of the geometric curve nonempty. Smoothness and geometric
connectedness give an integral curve after this base change. Its dimension
is at most one and it is Noetherian, so the complement of that open is
finite. The map taking an \(\Omega\)-point of the curve to its marked
point on the base change is injective by `ext_of_apply_closedPoint_eq`
and projection to the original curve. Thus `finite_bad` gives a finite
set \(S\) of geometric points.

For each point, `arc_exists` takes a formal coordinate, trivializes the
line and the outer torsor, and applies `toralDisc` using polynomial
generators over \(\Omega\). For any arc in those coordinates, the disc
meets the regular open by `FormalDisc.extend_preimage_ne_bot`. Hence the
discriminant series is nonzero. The pullback of the regular open is its
basic open. At the centre, membership in the complement says exactly
that the constant coefficient vanishes. For a nonzero series this is
equivalent to its order being positive. The lemma `centre_eq` identifies
this centre with the marked point used to define \(S\).

`local_index` uses `Local.lieDefectIndex` for finiteness and
\(2e_x+c_x=d_x\). It takes a lift using `Local.cameralMonodromyOfRegularArc`,
uses independence of the lift to obtain a single conductor, and applies
`Local.cameralRank` to every affine realization of the normalized model.

In `arc_value` the outer frame lifts to the given finite étale presentation.
Then `DiscCover.framed_square` and `FramedFibre.value_of_disc` show that
the Lie dimension \(e_x\) satisfies the local value condition for
`FramedFibre.fibre_sum`. This theorem supplies a finite set \(J\) such
that the sum on any finite superset gives `cameralDelta`. Apply it on
\(J\cup S\). Outside \(S\) the discriminant order vanishes and hence
so does the Lie dimension. The lemma `sum_values` removes the extra
points and sums the local equation, both with the conductor on the left
and with exact natural number subtraction on the right.
