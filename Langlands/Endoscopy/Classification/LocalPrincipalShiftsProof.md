# Removing the enlargement of the Levi row sets

`PacketTable.GLComparison.principalShifts` proves
`PrincipalShiftsStatement`. This reduction in the coset comparison for
Xu's (A.2) uses the definitions of `Orbit.Shift`, `Row.enlarge` and the
normalized densities of `Jacquet.DeepLevel`.

`PrincipalCuts.Orbit.Shift.value_eq` compares the original orbit of
\(p\) with the shifted orbit of \(zp\) for any test invariant by left
translation by \(z\). Centrality gives
\[
 x^{-1}(zp)\tau(x)=z(x^{-1}p\tau(x)).
\]
Cancellation identifies the two twisted centralizers. The auxiliary
lemma `orbital_eq` first identifies the subgroups, then uses the
heterogeneous equality of orbit measures to identify the quotient
measures. Induction on quotient representatives gives equality of the
weighted integrands. The discriminants agree by the shift hypothesis.

For a base coset \(Jm\), the normalized indicator of \(J\) is left
\(J\)-invariant. Its right translate with the Haar scaling factor is
therefore invariant under every \(z\in J\), for all \(m\) at once.

Take the levels, scalars and eventual bound from the enlarged comparison.
For each ambient row at each sufficiently large depth and each entry of
its finite lists, use the two preimage levels in `Row.enlarge`. This
selects a row in the original Levi set with bijections on sources and
targets. The preceding calculation identifies all the base coset values.
Compose the map into the ambient source with the inverse source
bijection. The shift preserves the absolute factor, so the scalar law
remains valid. Reindexing the two finite sums by the bijections preserves
both the source fibre conditions and the ordinary target sums.
