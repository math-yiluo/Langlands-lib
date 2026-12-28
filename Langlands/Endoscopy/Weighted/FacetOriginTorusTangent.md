# Reading the differential of a split torus action from characters

Let $S$ be a split chart, $α$ a geometric automorphism of its group, and $e$ an automorphism of the character lattice in chart coordinates. Suppose each torus point $h$ maps under $α$ to a torus point $h'$ satisfying

$$χ(h)=(eχ)(h')$$

for every character $χ$, where `S.L.weight` identifies lattice elements with characters. Assume also that the differential in the chart acts as `t.act v τ`. Then `SplitChart.toral_of_aut` gives

$$X((t.\mathrm{weight}\;τ)^{-1}(eχ))=X(χ)$$

for every additive linear form $X$ valued in the algebraic closure of the residue field. This is a comparison on the tangent space. An integral conclusion needs a separate argument about the action on the lattice.

## Proof

`SplitChart.torusMap` realizes the pullback $e^{-1}$ on characters using `IsSplitTorus.homOfCharacterMap`. The inverse comes from the convention that both a character and its argument move. `characterValue_torusMap` proves the evaluation identity on arbitrary test algebras by composition of characters.

Characters separate points of a split torus. Thus the composite of the torus inclusion with $α$ agrees on geometric points with the composite of the constructed torus map and the inclusion. Since the torus is smooth over the algebraically closed field, it is reduced. The target is separated, so `hom_ext_rationalPoints` gives equality of the morphisms in `inclusion_aut_eq`.

Apply the Lie action to the tuple $(X,0)$. Its image has toral part $Y=X\circ(t.\mathrm{weight}\;τ)^{-1}$ and zero root coordinates. The chart supplies tangent vectors of the split torus representing $X$ and $Y$. Cancel the Lie base change equivalence, use the equality of morphisms on dual numbers, and cancel the torus inclusion, which is a monomorphism. The torus map therefore takes the first tangent vector to the second. Evaluating characters and taking the infinitesimal coefficient gives $Y(eχ)=X(χ)$ by `IsToralTangent` and `LeviCoordinates.coordinates_apply`.
