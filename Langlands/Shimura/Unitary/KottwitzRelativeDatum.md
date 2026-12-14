# The relative similitude datum at one multiplier field

`FrobeniusExtension.relativeDatum` combines quadratic unitary coordinates over a multiplier field $F$ with a common cyclic unramified extension of the rational completion $k$. The hypotheses include inertia invariance for $F$ and the coefficient fields, compatibility of their scalar actions, and continuity of the action of $k$. This is a local construction for the product comparison in Clozel §6.1, pp. 282–285.

The extension of the original coefficient algebra $M$ sends $m$ to $m\otimes 1$ in the field coordinates of $M\otimes_k L$. Each component factors through an original field because its target is a field. The map is injective by scalar extension over a field and is a closed embedding by finite-dimensionality. The extended involution acts on the first tensor factor, so the extension respects conjugation. Compatibility with the scalar maps follows by evaluating the relative tensor equivalence on the image of $F$.

`upperTensor` changes from the relative scalar coordinates to $F\otimes_k L$, cancels the intermediate base change, and passes to field coordinates. On pure tensors it is the product of the extended multiplier and the extended coefficient. The final structure transports the original coefficient algebra along the identity ring equivalence to use the scalar action specified by the base model.
