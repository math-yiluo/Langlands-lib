# Packet shifts on a signed presentation

`SignedPacketShiftStatement` compares the packet factors with the ones used on the Whittaker model.

This is a derived comparison for the use of Theorem 1.8.1(1) in AGIKMS,
§D.2, pp. 181–182. It relates two choices of where to insert the residual
element in the operator of §1.10, p. 30. The normalization of the inducing
extension uses the type of character calculation in Lemma 6.3.1,
pp. 106–107.

Fix a `TablePlace` with nonarchimedean ambient group, a `SignedSource` $S$
as in `SignedPlaceActionStatement`, packet coordinates with source and
target rows, an action $T$ agreeing with the table self-maps on words, and
`LiftData` $J$ for this action. In particular the signed hypotheses include
the signed Levi action, residual and block Whittaker data and the transfer
matching at this word. Write $z$ for the word, $n$ for its normalizer
class, $x$ for the given representative of its Weyl part, and
$m=(1,S.ε)$ for the residual correction. Assume the shift selected by $J$
at the first component of $n$ is the lift of $m$ by the table's parabolic
section. This is an equality in the parabolic. For ordered charts it follows
from the first clause of `PacketCoordinates.WordShifts` when $S.ε$ is
the chosen `OrderedSwap.shift` and the key is in range. The statement
itself only needs this local equality.

* The left corrected representative $\widetilde m x$ is also $x$ times
  the packet shift.
* On every inducing class $c$, write $\pi$ for its inducing representation
  and $E$ for the original extension. The packet extension is
  $\pi(m)E$, the map `shifted` from `LeviSignedTrace`. It fixes by
  precomposition every Whittaker form for the product subgroup and character
  in $S$.
* Given a `GenericRealization` for $c$, there is a lift with that corrected
  representative and an intertwining equivalence for it whose linear map is
  exactly the packet extension. In the same realization, with its original
  family and scalar at the Weyl element, the normalized operator at this lift
  takes the values `J.raw` on every transported section at every group
  element. The paired self-map carries transported sections to the transports
  of their images under $T(c,n)$. Transport is the identity on functions.

The signed Levi action fixes $m$, which permits commuting $E$ past $\pi(m)$.
This identifies the extensions before applying the equality of paired
self-maps in `ShiftedRealizationStatement`. Injectivity then identifies
the raw values. No existence of packet coordinates, transfer matches or
generic realizations is asserted here.
