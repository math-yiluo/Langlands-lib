# The rational fibre of the semisimple part

Arthur, *A stable trace formula II*, §1, pp. 11–13, associates to an
invariant basis vector a semisimple conjugacy class in the quotient by the
central torus. In (1.4) the first sum runs over rational semisimple classes
of the quotient with that localization. `RationalFibre q c` implements
this index for a global central extension `q` and a semisimple class `c`
in the sense of the distribution basis of *A stable trace formula I*, §7.
In particular one can take `c = D.semisimple γ`. The fibre can be empty.

## Passage to the quotient

`indicesAt` applies the local component bijections. Injectivity follows
coordinate by coordinate, and compatibility with global indices follows
from the localization squares. On a fixed tuple `pointsAt` applies the
local quotient maps. These maps are surjective on points by the induced
torus property. Taking a lift independently at every place gives
surjectivity of the product. The component kernel equalities and the
specified identifications of local tori show, again coordinate by
coordinate, that the kernel is the image of `embedAt`.

`projectClass` remembers the tuple and takes the conjugacy class of the
image. It is constant on each orbit by central multiplication and
conjugation by a subgroup, since central factors map to one and
conjugators project. For the full conjugating group the converse holds.
First recover equality of the original tuples by injectivity. Then lift a
conjugator and express the discrepancy between the conjugated point and
the desired lift as a central factor using the kernel equality. The
converse here is only asserted for the full group.

## Localization

The height subgroup suffices for constancy. Each `c` contains an orbit
representative, obtained by taking both multipliers equal to one. Thus
there is a unique common image `quotientClass q c` and `projectClass_eq`
computes it on any lift in `c`. `LocalComponentClasses Q S` allows arbitrary
conjugacy classes in the target so equality can be tested without semisimplicity
witnesses. `RationalFibre` imposes equality with this image on the
localization of a rational **semisimple** class. If the set of places
contains the archimedean places, the component of any two such classes
agrees by injectivity on global indices. The definition retains the
individual rational conjugacy classes in this component.
