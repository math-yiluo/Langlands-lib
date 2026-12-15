# Bounding the gallery multipliers and parameters

`cartanGalleryBounds` first checks continuity of the multiplier in its argument separately for the two branches, using the algebra exponential. Induct on the length of a prefix. The initial compact set is the singleton identity. At each step take the union of the two multiplier images of the closed unit disc and multiply this compact set on the right by the previous set of accumulated factors. Adjoin the preceding set as well, so every earlier operator retains its factorization.

For parameter $i$, use the continuous linear functional that reads the corresponding root coefficient of the operator applied to the triple's Cartan vector. Its operator norm, a common norm bound for the accumulated factors and the constant coefficient subtracted in the parameter formula give a bound proportional to $1+\|T\|$. One plus the sum of the nonnegative bounds gives a positive constant valid also for an empty gallery.
