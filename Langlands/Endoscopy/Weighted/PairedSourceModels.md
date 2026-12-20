# Unramified paired families on prescribed diagrams

In the transfer of the nonstandard identity of Halleck-Dubé, *The
weighted fundamental lemma for non-split groups*, §17, the two stable
sums can have different diagrams. To compare each with its analogue
over a second field, prescribe both diagrams in advance. For example,
they can be the diagrams from two local families over that field.

`StableLieFamily.ModelInputs` asks for `LocalModelInputs` on each
reachable row of the trivial induction. This includes integral models,
rational pinned representatives, the height identification and the
existence of class sums with standard measures. It asks for no ordinary
inducing character. The geometric inputs are hypotheses here.

`PairedSourceModelsStatement` starts with two invariant integral
functionals on the first character lattice. One cuts out the first
Levi, and the other is regular on its roots. The assertion transports
these conditions to the second Levi. This follows from the common
action and the equality of the corresponding root lines after rational
pullback. Clearing a nonzero denominator preserves vanishing.

In positive characteristic above both `pairedPrimeBound` and the order
of the splitting quotient, the row inputs then give unramified families
with the prescribed diagrams and standard measures at all rows. The
frame on the second side is the transport of the first frame. The
construction uses the divisibility of the Weyl orders and the transport
of directions in `LocalModel`. The standard measures may subsequently
be replaced by paired measures using `PairedLocalMeasuresStatement`.
