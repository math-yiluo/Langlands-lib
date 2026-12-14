# The unpolarized rational Dieudonné comparison for an arbitrary virtual reference

For a regular rational entry in the division case, `VirtualReference.exists_witt_reference` proves `HasWittBimodule` for the supplied reference and any virtual Dieudonné realization. It gives an isomorphism from the algebra over the rational Witt vectors to the dual isocrystal. Left multiplication by the original algebra and right multiplication by the generated field correspond to precomposition with the respective pullbacks. No Frobenius or pairing condition is imposed at this stage.

Write $F=K[\gamma]$. The commutant property and the common centre in the reference give `jointEnd`, a rational action of $F\otimes_K A$ on the abelian scheme up to isogeny. It is faithful because the source is simple and the target admits the faithful field action. `dualAction_injective` keeps this action faithful on the dual isocrystal after scalar extension.

The prescribed dimension and `dieudonneDual_finrank` identify the dimension of that space with the rational dimension of $A$ by `harris_algebra_finrank`. Regularity identifies the centralizer of the generator with $F$. The centralizer after scalar extension is therefore commutative by `baseChangeElementCentralizer`. Applying `exists_regular_frame` and evaluating separately on each factor gives the two required intertwining identities.
