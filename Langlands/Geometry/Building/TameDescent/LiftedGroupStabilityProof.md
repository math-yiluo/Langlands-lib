# Galois invariance of the translated filtration in an apartment lift

`liftedGroupStability` proves `LiftedGroupStabilityStatement`. Write
\(K=F^{\rm nr}\), \(L=l^{\rm nr}\) and \(\Omega=l^{\rm sep}\).
The argument takes place entirely at the chosen upper depth. The
stability question comes from Kaletha–Prasad, *Bruhat–Tits Theory:
A New Approach* (2023), Proposition 12.9.4, pp. 464–465,
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The proof uses the Library's comparison of charts under field
isomorphisms and also works at depth zero.

## The coefficient action

A \(K\)-automorphism of \(L\) is an \(F\)-automorphism. Extend it to
\(\Omega\), which is a separable closure of \(F\) by transitivity.
In `invariant_over_base`, the spectral valuations computed from \(F\)
and \(l\) induce the same ordering on the algebraic extension. This
follows from uniqueness of the extended valuative relation over \(F\).
An \(F\)-automorphism preserves the spectral norm from \(F\), so the
two values before and after applying the automorphism are equal also
for the spectral valuation from \(l\). Taking normalized logarithms
preserves the equality. This gives the valuation square required for
the character filtration. Separately, `order_invariant` gives the
integer order comparison on \(L\).

Let \(H=(G_l)_L\). The tower isomorphism \(H\simeq G_L\) transports
the coefficient action to an automorphism \(\theta\) of \(H(L)\).
`stable_under_act` realizes \(\theta\) as extension along the field
automorphism followed by an isomorphism of the resulting group to
\(H\). This description lets `chart_stability` apply
`map_depth_of_translated_chartIso` to the upper group.

## Translation and the lifted point

Write \(x=B.e(z)\), \(p=h_L\), and \(D\) for the group at \(x\) of
depth \(r\). By `exists_action` and the upper comparison
`upper_properties` in `LiftedCompatibility`, the action on the lifted
local building intertwines the action on \(L\) with its restriction to
\(l\). Thus the chart isomorphism \(E\) over \(\theta\) fixes the
translate of the apartment point by \(p\).

The chart formula gives
\[
 (p^{-1}\theta(p))\cdot E(x)=x
\]
where apartment points are viewed in the building. Apply the translated
chart comparison with \(q=p^{-1}\theta(p)\). It gives
\((\operatorname{Int}(q)\circ\theta)(D)=D\). Conjugating by \(p\)
proves that \(\theta\) preserves \(pDp^{-1}\). This is the calculation
in `translated_invariance`.

Finally, `act_over` identifies the action transported through
\(H\simeq G_L\simeq(G_K)_L\) with coefficient conjugation over \(K\).
`push_invariance` transports the subgroup equality through this
isomorphism. Its composite with the original inner translation is
precisely `liftedTameIso`. The proof uses no descent comparison of
groups or Lie lattices at different depths.
