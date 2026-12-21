# Split root data carried through a field chart

Suppose a chart over a field $L$ identifies a torus inclusion with the base change
of the torus inclusion of a split pinning over $k$. Suppose also that the root
datum of the pinning is identified with an abstract datum $D$.
Then `field_chart` gives a split maximal torus and a reduced root datum of the
group over $L$. It specifies both the images of the roots of $D$ and the pairing
of every weight with every coroot. The weight map first takes the inverse of the
given identification, then extends the character to $L$ and precomposes it with
the inverse torus chart.

The construction combines field extension of split pinnings with transport of a
root datum through an isomorphism of torus inclusions. A map of field spectra is
first expressed as the spectrum of a ring map so that the field extension lemma
applies. Each step preserves the pairing. For the original identification this
follows from transposition of the weight and coweight maps and the formula on
coroots. This explicit description of the weight map also allows a subsequent
calculation of its Galois action.
