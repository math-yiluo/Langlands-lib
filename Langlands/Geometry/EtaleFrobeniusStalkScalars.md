# Projection of Frobenius at a fixed geometric point

`pointCoefficient` is the composite of the inverse images from the closed model to the geometric fibre, along a correspondence leg, and along a geometric point. If that point is fixed after composing the leg with \(F_j\), its square gives the inverse-image map used in `pointFrobenius`. `localOperator_eq_pointFrobenius` identifies the sections of this map with the local operator for identical legs and the identity coefficient morphism.

The scalar-extension comparison for the three inverse images intertwines `pointFrobenius` by compatibility with composition and commuting squares and by `frobeniusCoefficient_extendScalars`. When scalar extension is projection of a product ring to one factor, `pointSectionsFactorProjectionIso` uses `sectionsFactorProjectionIso` after the inverse-image comparison. Naturality of the section comparison then intertwines the two operators on sections.
