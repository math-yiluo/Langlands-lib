# Support rank through a standard parabolic

The sign comparison in AGIKMS §5.4 involves the dimension of the split
component of a cuspidal support. This module relates that rank for a
connected packet label to cuspidal data **inside a standard Levi**.
It uses the rational support categories of `Aubert.General` and the
identification of the packet rank in `LocalAubertRank`.

Fix a rational chart `D`, a subset `K` of its simple roots and a subset
`J` of `K`. Write `I = leviIndex K J` for the same subset in the ambient
root system. `D.LeviSeries K J τ` means that the smooth representation
`τ` of the standard Levi at `K` is a subquotient of normalized induction
within that Levi from an irreducible cuspidal representation at `I`.
The definition uses the intersected parabolic and its actual unipotent
radical. It places no simplicity or finite length requirement on `τ`.

* `LeviSeries.induced` applies preservation of subquotients and induction
  in stages. Every irreducible subquotient of the ambient induction of `τ`
  belongs to the cuspidal series at `I`. For the pullback of a packet
  representative, `pointSeries_induction` and `rank_induction` therefore
  identify its support series and its rank.
* `rank_jacquet` supposes that `τ` is nonzero and occurs as a subquotient
  of the normalized Jacquet module of that pullback at `K`. The induced
  representation of `τ` is nonzero by surjectivity of evaluation and has
  an irreducible subquotient `ξ`. Exactness puts `ξ` in the induction of
  the Jacquet module. Stability under this composite puts `ξ` in the
  support category of the chosen support of the packet representative.
  By the first result it also belongs to the support category at `I`.
  Cuspidal support association, including transport of cuspidality by
  conjugation, shows that the two indices are associated. Their
  cardinalities agree, so the packet rank equals the rational character
  rank of the standard Levi at `I`.

Both conclusions use the literal pullback along the topological group
isomorphism of the chart. Applications to product coordinates still
require the inner induction presentation and the comparison of the
relevant product subquotient with the standard parabolic functor.
