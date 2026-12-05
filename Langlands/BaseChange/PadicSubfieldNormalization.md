# Integral closure and canonical orders in a tower of p-adic fields

Let `L/F` be a finite extension of p-adic fields. The integral closure of
`𝒪_F` in `L` is the canonical integer ring `𝒪_L`, with the same inclusion
into `L`. The orders defined by these rings agree on `Lˣ`. In particular,
the relative ramification index computed by the integral-closure
construction multiplies the absolute ramification index of `F` to give
that of `L`.

## Proof

The canonical integer rings of `F` and `L` are the integral closures of
the integer ring of `ℚ_p` in the respective fields. Integrality ascends
from the base integer ring to `𝒪_F` and descends by transitivity, since
`𝒪_F` is finite over the base integer ring. This proves equality of the
subrings and gives `padicSubfieldIntegerEquiv`.

Under that equivalence, an irreducible integer has canonical order one
and an integer unit has order zero. A uniformizer-power decomposition
therefore shows that the set of possible exponents in
`subfieldNormalizedValuation` is the singleton consisting of the
canonical order. For the ramification index, the image of a base
uniformizer is a unit times the upper uniformizer to the relative
ramification index. Taking its order and using the relative
algebra-map formula for canonical orders proves the multiplication law.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues sur les groupes
linéaires : un lemme fondamental*, VII 1–2, printed pp. 886–887. The
comparison identifies the integral-closure arithmetic of the scale
field with the normalized valuation and relative ramification index
used in those passages.
