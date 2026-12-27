# The paired family of oriented rotation classes

Fix a presentation in chamber order and a decomposition $L$ of the real Weil parameter into orthogonal blocks. Let $U$ be an equivalence from the oriented discrete series classes to assignments of signs with the same signature as a reference $z$. A rotation model supplies one such equivalence by `spectralSigns` under its hypotheses.

`Frame.rotationPacket` forms a `PairedPacket` with one occurrence per oriented equivalence class. The representation is a representative selected by the quotient and its pairing is `Presentation.label` at the signature given by $U$. Membership in the oriented family gives the discrete series condition modulo the split component with trivial split character. `classCharacter_spec` supplies a regular character function for the representative, using the measure on `R.zeroGroup`. Two of these representatives are equivalent exactly when their occurrences agree.

`rotationPacket_pairing_injective` separates the occurrences by their characters of the special occurrence quotient. The trivial character occurs precisely at $U^{-1}(z)$, because division of the reference signs by themselves gives the constant positive signs. These properties hold for every indexing $U$. They do not identify a Whittaker-generic representation or assert the local Langlands correspondence for this family.

`componentCharacter` is the sum of the regular character functions with the pairings at a given element of the additive occurrence quotient. On the projection of an actual centralizer element $y$ the weights are those of `rotationLabel` on the signs of $y$ modulo scalars. The sum is independent of the chamber-ordered presentation at fixed $U$ by `Presentation.label_eq`.

`componentCharacter_inversion` recovers the value of each regular character by summing these weighted sums over the occurrence quotient against its pairing and dividing by $2^m$. Here $m+1$ is the number of planes. The proof transports the sum via `componentEquiv` and reindexes the oriented classes by $U$, reducing the identity to `rotationTransform_inversion`. The relative signatures only need to give distinct rows of the character table.
