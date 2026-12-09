# Holomorphic stalks and germs of scalar functions

`complexHolomorphicStalkToGerm` sends a section representative of a stalk element to the
germ of its scalar function, extended by zero off its domain. The value outside the domain
does not affect the germ, so the maps on sections are compatible with restriction and induce
a ring homomorphism on the stalk. Equality of function germs gives equality of the section
representatives on a common neighbourhood, hence the homomorphism is injective.

The image consists of germs represented by functions satisfying `IsComplexAnalyticAt`.
A section has such a representative by the defining local predicate. Conversely, an
analytic function germ gives a section on an open neighbourhood because analyticity
persists near the point. Pullback on holomorphic stalks composes the representative with
the map of complex points. The image of a regular germ is represented by its scalar
evaluation function.
