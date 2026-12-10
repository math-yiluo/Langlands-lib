# Placewise factorization of the archimedean simple-root argument

The factorization of the global intertwining integral into local rank-one
integrals in Kazhdan–Patterson, *Metaplectic forms*, §II.1, motivates the group
identity used here. The statements follow internally from the cover's restricted
product and the canonical lift of an adjacent transvection.

`coverMap_restrictIn_archimedean_eq_list_prod` identifies restriction to the
infinite places with the ordered product of the singleton restrictions. At a
given place, exactly one factor retains that component. A finite place has
identity component in every factor. The product identity therefore holds in the
restricted product before applying the cover map.

`coverMap_restrictIn_simpleRoot_argument` describes the singleton argument. The
idempotent for the chosen place retains its additive coordinate and kills all
others. The simple inversion group has one coordinate, so its restricted lift
is the canonical transvection at that place. Its Weyl factor comes from the same
singleton restriction of the given representative, which retains its phase.

`kpArchimedeanIntertwiningArgument_simpleRoot_eq_list_prod` collects the
placewise factors and places the archimedean part of the right translate after
the product.
