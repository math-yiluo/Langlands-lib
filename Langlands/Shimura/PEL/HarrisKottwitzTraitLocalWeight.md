# The normalized weight of a fixed point

For the correspondence with transporter $\operatorname{op}(g^{-1})$, `PointCountHeckeCoefficients.traitLocalWeight` divides the local operator trace by the transport scalar. `traitFixedPointSum_eq_localWeight` distributes this division and the coefficient embedding over the fixed point sum. It uses multiplication of a `finsum` by a field element and injectivity of the embedding.

For a fixed tuple and an away frame representing the level orbit, `traitLocalWeight_eq` expresses this weight as the trace of the coefficient action at the ordinary framed Frobenius evaluated at the coefficient prime. The witness of `exists_fixedPointTrace_eq` gives the action on the frame. Evaluation at the algebra unit, injectivity of the frame and `pointValue_injective` identify the ordinary point with `traitFramedFrobenius`.

`traitLocalWeight_character` applies when the triple has geometrically matching away components and its away entry is conjugate to this framed Frobenius. The proof composes these conjugacies at the coefficient prime, applies `trace_actVia_matching` after embedding the coefficient completion in the complex numbers, and identifies the resulting point trace with the character of `coefficientRepresentation` at the real diagonal point of the rational entry.
