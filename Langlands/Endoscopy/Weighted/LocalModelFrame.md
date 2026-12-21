# Root data in the generic and special frames of a pinned twist

Let a torsor for the based automorphisms of a datum $D$ twist both a split
pinned group and its torus over the ring of integers. Assume that the torus map
in every chart is the split torus inclusion. Two consequences of such charts
are needed to identify the fibres.

* `frame_special` proves that the special fibre of the torus is maximal given a
  frame over an extension of the residue field.
* `frame_generic` uses a frame over the separable closure whose Galois translates
  are specified by the unramified quotient and the based action. Over that field
  the torus is split and maximal. The lemma supplies a reduced root datum for
  the inclusion, a bijection on root indices and an integral isomorphism of
  character lattices. These identify the roots, the pairings with coroots and
  the prescribed Galois action on characters.

## Reading a chart over a field

For either fibre use a field point with a frame. The comparison of torus
inclusions is the composite of three commutative squares. The first passes from
direct to iterated base change of the split inclusion. The second is the chart
square of the two twists. The third passes from direct to iterated base change
of the descended inclusion. The result is exactly the square needed by
`field_chart`. The equivalence of the split pinned datum with $D$ takes the
character indexed by $x$ to $x$. Compatibility with iterated scalar extension
therefore expresses the weight of $x$ as the character indexed by $x$, extended
through the two base maps and precomposed with the inverse torus chart, then
transported to the iterated base change of the descended torus.

For the special fibre, the descended inclusion is closed by the chart
criterion. Maximality thus descends from the residue field extension.

## Galois action

Transport through the final base change comparison commutes with the action of
an automorphism over the generic point. By `transportCharacter_chart`, when the
frame changes by $d$, the inverse pinned torus automorphism acts by
precomposition on the split character. Its canonical transport fixes it since
it is defined over the original base. Pullback commutes with extension, and
`splitOuterTorus_char` identifies the resulting character with the one indexed
by $d(x)$. Taking $d$ to be the specified image of a Galois element gives the
claimed formula.
