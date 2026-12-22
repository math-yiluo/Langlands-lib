# The point label of a segment socle

For a segment $\Delta=[\rho_0,\nu^{d-1}\rho_0]$, let `memberLabel Δ` be
the multisegment consisting of its $d$ one-point segments. The definition
uses the Speh multisegment of the midpoint singleton, of length $d$.
`memberLabel_centered` expresses it directly in terms of $\rho$ when
$\Delta$ is `tadicCenteredSegment ρ d hd 0`. The degree is that of $\Delta$.

This is a derived GL identification for the swapped base of the mixed
calculation in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, Corollary 4.5.3 and §7.6.
`segmentRow_of_memberLabel` takes a representation of the matching degree
which is a Langlands head for `memberLabel Δ`. It supplies a `SegmentRow`
with precisely this segment, including the strong socle property of the
given representation after rank transport, and a special head for the same
segment.

For an actual representative of $\rho_0$, `ordered_down` uses the
precedence-ordered datum `TadicBlockSteinberg.downDatum`. Its $i$-th
one-point segment is based at exponent $d-1-i$, the sum of the midpoint
shift and the corresponding centered shift. Each factor is a segment
head by the one-point result `singleton_isSegmentHead`. The product
identifies with decreasing induction. `OrderedModel.head` therefore
puts the given representation at its strong head. By
`segmentZelevinskyConstituentExistence` an increasing socle is also a
strong head of this same decreasing induction. Comparing the two with
the canonical head transports the full socle property to the given
representation. `segmentSpecialConstituentExistence` supplies the
remaining special head.
