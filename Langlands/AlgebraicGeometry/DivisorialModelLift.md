# Lifting a dominant morphism to the divisorial model

`divisorialModelStalkLift` takes a dominant morphism of integral schemes, a
valuation stalk of its source and a proper model exposing the restricted
valuation's center at height one. The homomorphism from the restricted
valuation ring to the source stalk gives a morphism from the local scheme to
the new model. It commutes with the original morphism and takes the closed
point to the specified center.

`exists_partialMap_to_divisorialModel` spreads this morphism out on an open
neighborhood of the valuation point by the local finite type of the
modification. The resulting partial map still lifts the original morphism and
takes the chosen point to a height-one point. This implements the lifting step
in [Milne, *A Proof of the Barsotti–Chevalley Theorem on Algebraic Groups*,
§4, Lemma 4.4](https://arxiv.org/abs/1311.6060v2).
