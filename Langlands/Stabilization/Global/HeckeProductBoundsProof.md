# Bounding translated products

`heckeProductBounds` proves `HeckeProductBoundsStatement`. Work on one
active ordinary target at a time.

1. Pull back the local coefficient spaces to functions on a common set of
   translation parameters. Finite generation is preserved by linear images.
   The lemma `products` uses induction on the finite set of places and
   multiplication of finitely generated submodules to bound pointwise
   products. For an empty product it uses the span of the constant one.
2. Left or right translation by an element in the outside unit subgroups
   preserves the entire predicate of admissible central shifts. On the
   right this uses centrality to commute the shift with the translation.
   Thus `outside_translate` preserves the value including the chosen
   character factor. For the remaining factors, pullback by a group
   isomorphism carries either translation to the corresponding local one.
   The transport scalars and the outside value at the original argument
   act by scalar multiplication. The lemma `translated` therefore bounds
   both coefficient functions in the same finite-dimensional space.
3. At infinity use the compact subgroup itself as parameter space. At
   the finite places use the given open subgroup. Every assembled test
   separately has an open level by membership in the global Hecke space.
   In the finite-dimensional space from step 2, take the span of those
   functions constant at their identity value on some open subgroup.
   `commonLevel` extracts finitely many such generators and intersects
   their levels. Linear combinations then agree with their identity value
   on this intersection. Intersect also with the original parameter
   subgroup and the finite compact of the Hecke datum. Inversion preserves
   this level, so the same argument works for the left translation written
   with an inverse and for the right translation. At infinity the outside
   hypothesis of `translated` holds because an archimedean element has
   trivial components at all finite places. The field `ordinary` makes the
   automorphism `θ` of the target the identity, so the twisted right
   translations in `HasBound` are the right translations bounded above.
4. Collect these bounds over the active data. The assembly condition
   already gives the required vanishing at inactive data.
