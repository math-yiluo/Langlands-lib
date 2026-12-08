# Gluing real level-slice representatives

The matrix chart pulls a smooth quotient function back to a continuous
function on its multiplier-one orbit. For a finite-level fixed Hilbert
vector, the adjoint slice embedding agrees with that vector almost
everywhere over the slice after pulling back by the slice projection.

`exists_continuous_of_multiplierOneSliceRepresentatives` first glues the
orbit representatives on each real slice. It then pulls the slice
representatives back to the adelic quotient and glues them there. The
measures are positive on nonempty open sets, so continuous representatives
of the same class agree pointwise on overlaps. Compactness gives a finite
subcover at each gluing step, which gives the almost-everywhere agreement
of the resulting function with the original vector. The theorem keeps
the pointwise matrix-orbit formulas for the glued function.
