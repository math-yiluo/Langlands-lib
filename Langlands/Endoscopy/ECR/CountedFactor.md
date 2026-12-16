# Small twisted derivatives from ordinary counts

This is a criterion for the two small cases in the proof of Corollary C.4.2 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3. It uses the selection of Appendix C.2 and separates the ordinary occurrence calculation from the comparison of extensions.

Take an admissible finite-length smooth representation $B$ of $H\times K$ with an involutive extension over the product automorphism. Fix an admissible irreducible outer representation $\tau$ of $H$ with an extension and a selector for it. The input counts below are values on the **ordinary** character of $B$. The output of the selector is evaluated on its **twisted** character.

* `Selector.zero_of_count` proves vanishing when the outer count is zero. Choose an invariant series by `exists_series`, use `apply_series` to retain only its fixed steps, and use `absent_of_count` to exclude every one of them. `reduced_of_count` transports the vanishing by a linear realization, giving the next-step vanishing whenever the derivative is so realized.
* `Selector.signed_of_counts` assumes an outer count of one and a nonzero refined count for an admissible irreducible middle class $\pi$. The series and `singleOfCounts` isolate the unique occurrence. Its character is the character of any given involutive extension of $\pi$ up to sign by `TensorPiece.character_signed`.
* `Spectrum.SmallFactor.ofCounts` constructs the order-one factor from these same counts. It chooses a series internally and passes the selected occurrence and the resulting expansion to `ofPieces`. This uses effectiveness of the ordinary derivative and a nonempty multiplicity-free target packet to resolve the sign as $+1$. The calculation requires a stable comparison diagram, the specified realizations of the transferred target and derivative, and vanishing of the next derivative at the target.

The criterion leaves the ordinary counts and transfer identities for a specific Jacquet module as hypotheses. In particular, the count of a type on constituents is computed additively on ordinary characters, without applying an exactness assumption to a multiplicity space of $B$.
