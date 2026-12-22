# A compact Cartan criterion using the full Weil class

`Frame.CocycleParameter` tests a genuine character $\tau$ of the $Q$-cover
against a real Weil representation $\beta$ of dimension `s.NO`. It requires a
compact torus cocycle $b$ whose corrected standard lift has the general linear
conjugacy class of $\beta$. Pull its ordinary character back along the frame,
change positive systems from $P$ to $Q$, and form the genuine character. This
must equal a translate of $\tau$ by an element of the real Cartan Weyl group.
The criterion is invariant under a change of representative of $\beta$ by
`cocycleParameter_congr`.

This is a consequence of the corrected standard lift in `ProductRealTorusCompare`
and the pullback comparison in `ProductRealPullback`. The distinction between
the ordinary character and the shifted exponent reflects the subtraction of
$\rho$ in the formula of Kaletha–Mezo, arXiv:2605.06922v1, p. 21 and the
chamber factor on complex units in the proof of Lemma 5.2.2, p. 34.

* `CocycleParameter.based` restricts the trace equality to the circle and uses
  `TorusCocycle.lift_circle`. This implication is independent of any choice of
  a discrete sum.
* For angular factors of a discrete sum, `BasedParameter.cocycle` recovers a
  signed spectrum $e$ from `basedTrace_iff`. The cocycle `ofWeights e` has the
  required ordinary character. Its full Weil class is prescribed by
  `lift_class_iff`. The same real Weyl element works in both descriptions.
* `cocycleParameter_iff_spectral` composes these implications with the
  differential and central character comparison. `CocycleParameter.occurs`
  gives membership in `SpectralFamily` under independence of the frame forms,
  the discrete series and regular character hypotheses, and `StrongFormula`
  with a nonzero scalar.

Matching the standard class can allow both sign parities in type D. The proof
makes no identification of the signed placements with the real Weyl group and
does not deduce a packet classification or a character formula from the class.
