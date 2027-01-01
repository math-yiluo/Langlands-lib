# The full corner for the alcove fixer

`iwahoriHeckeCorner` proves `IwahoriHeckeCornerStatement` by applying
`iwahoriHeckeCorner_of_formulas` to `iwahoriWeylLift`, `iwahoriBruhat`
and `iwahoriIndex` for the same inherited chart. The construction uses
`Chart.compactOpenAlcoveFixer` from `FacetAlcoveTopology`. Its underlying
subgroup is the pointwise alcove fixer, and the construction works for
each Haar measure on the rational points.

First, the action on the graded coordinates supplied by a lift preserves
wall parameters by `FacetHeckeWallParam`. The minimal roots are constant
on positions because a difference of positions is a relative direction.
For a simple reflection, the panel subgroup contains precisely the base
fixer and the double coset of any lift of the reflection. Indeed, Bruhat
decomposition expresses every panel element using a lifted motion fixing
the wall pointwise. The uniqueness result in `FacetHeckeReflection` leaves
only the identity and the given reflection. Two lifts of the same motion
differ by an element of the base fixer, and Bruhat uniqueness separates
the two double cosets.

The lift formula supplies representatives. Composition of the actions
shows that products of lifts lift products. The Bruhat formula indexes
all double cosets, and the index formula identifies the relative indices
with the wall products. `FacetHeckeLength` gives multiplicativity for
additive lengths. Its other length rules and the right descent of
`FacetHeckeDescent` give spanning by the standard elements through
`FacetHeckePresentation`. Applying `Transport.exists_heckeCornerEquiv`
from `FacetHeckeCornerReduction` yields the algebra equivalence and its
specified values on every lift.
