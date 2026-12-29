# Covering the critical class by the sites of a single character

`criticalCover` takes the set of sites with the distinguished character.
On it `SiteParity.Data.distinguish` makes the Boolean target injective.
Its image is finite, so the set has a finite enumeration with at most
two elements.

In the constant case every site belongs. Otherwise a site outside the
enumeration has transfer determinant different from the parameter
character. Indeed, equal Hecke characters would give equal labels under
the common reading function, and the parameter label equals the one at
the distinguished site. Applying `heckeDeterminant` gives `Excluded`.
Its `empty` field gives the required fibre vanishing for every radius.

Both members of any selected pair of the given character belong to the
enumeration. If their underlying indices differ, the pair has cardinality
two. The cardinality bound then gives equality by inclusion.
