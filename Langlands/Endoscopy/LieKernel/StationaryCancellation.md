# Cancellation on a disjoint family of balls

This is the measure theoretic part of the stationary phase argument for the Lie algebra kernels. It applies to a measure space with a continuous map $j$ into an ultrametric space. The balls used below are pulled back by $j$.

`cancel_translation` compares the integral over a measurable set with its pullback by a measure preserving automorphism preserving that set. If the integrand gains a constant factor different from one, the integral vanishes.

`localize` allows the radius to depend on the centre outside the chosen measurable region. Assume each such ball stays outside and the radius is positive and constant throughout it. Two intersecting balls then have the same radius and coincide by the ultrametric inequality. The distinct balls form a disjoint cover of the complement by nonempty open sets. Separability makes this family countable. For an integrable function whose integral vanishes on each ball, countable additivity now gives the desired equality of the whole integral and its restriction to the region.
