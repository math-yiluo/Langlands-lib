# Restriction of an orbital class

The product of orbital indices in J. Arthur, *A stable trace
formula I. General expansions*, §2, pp. 30–31, requires orbital
classes compatible with the central character and the height
domain. `originalClass` constructs the original factor of an
enlarged orbital class as soon as one of its points restricts
into the original height domain. The original places contain
all infinite places, and the central points there must belong
to the height domain.

`Character.Compatible` uses all conjugators when testing the
translation stabilizer. For a point of a semisimple class,
`of_mem` cancels the central shift of a representative and
transports a conjugator back to that representative. Height
correction then supplies a conjugator in the height domain.
`restrict` extends a stabilizing translation and conjugator by
the identity on the complementary places. Factoring the character
shows that it is trivial on the original stabilizer.

`exists_original_class` restricts a pair of representatives in
Jordan decomposition. The orbit product formula and cancellation
in the height subgroup transfer the height condition to the first
representative. The unipotent factor has trivial height, so the
semisimple representative is also in the height domain. Applying
the character argument to this representative gives a valid
semisimple class and hence an orbital class at the original places.

`originalClass_val` identifies the resulting class with the full
orbit of the restricted point. `mem_originalClass` and
`originalClass_unique` show that every point of the enlarged orbit
restricts into it and that any orbital class containing such a
restriction agrees with it. The construction does not impose a
boundedness condition on the complementary places.
