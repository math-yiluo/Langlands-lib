# Generic points of irreducible fibers

`fiberGenericPoint` places the generic point of an irreducible fiber in
the total scheme. It specializes to every point of the fiber. A map
between irreducible fibers that surjects onto the target fiber takes
their generic points to one another. Scheme pullback squares give
this surjectivity, including when the residue fields change.

For a composite `X → Y → Z`, suppose a point `y` of `Y` has no proper
generalization in its fiber over `Z`. If the fiber over `y` and the
composite fiber over its image in `Z` are both irreducible, the two
fiber generic points in `X` agree. The proof compares specializations.

For a dominant morphism `f : X → Y` of integral schemes, let `x` be a
point with a discrete valuation stalk and `f(x)` a nongeneric point of
`Y`. The zero prime and maximal ideal of the stalk give the generic
point of `X` and the point `x` as its possible generalizations.
Dominance sends the generic point of `X` to the generic point of `Y`,
so every generalization of `x` in the fiber over `f(x)` equals `x`.
If that fiber is irreducible, its generic point is therefore `x`.
