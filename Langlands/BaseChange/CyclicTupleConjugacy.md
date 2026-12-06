# Twisted conjugacy of cyclic tuples

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, V 7 (printed pp. 872–873), uses
the product of the components around a cycle to identify residue
orbits with conjugacy classes in one component. The product-fiber
count then gives the contribution from tuples in a product of the
same parabolic subgroup.

`cyclicTupleConjugacy` proves the orbit correspondence for any group.
Under a twisted conjugation the ordered product is conjugated by the
first component. Conversely, the cyclic product chart permits one
to prescribe that first component and all but the last component
of the resulting tuple. Equality of products forces equality of
the final components.

`card_cyclicTuples_of_product` gives the finite count. A tuple is
equivalent to its product together with its initial components,
since the final component is recovered by division on the left.
Applying the count inside a subgroup gives one factor of its
cardinality for each initial component.
