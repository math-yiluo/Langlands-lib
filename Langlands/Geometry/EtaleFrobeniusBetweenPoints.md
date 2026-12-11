# The local Frobenius operator between the two legs of a correspondence

The map `correspondencePointSectionsMap` is the pullback of the correspondence coefficient to a point, expressed on the sections of the coefficient systems pulled back along the composite with each leg.

Suppose the second leg is twisted by an iterate of absolute Frobenius and its composite with a point agrees with the first leg. If \(g\) inverts that iterate on the point field and carries the first-leg point to the second-leg point by precomposition, the local section operator is pullback along \(g\) followed by `correspondencePointSectionsMap`. The equality uses `modelPointSectionsIso` to express the source and target as sections over the first-leg point.

The canonical étale Frobenius comparison, pulled back to the second-leg point, cancels forward Frobenius pullback by naturality. Inverse-image and section-pullback composition identify its inverse with pullback along \(g\). Factoring the inverse-image square at the agreement point inserts the first-leg comparison, the Frobenius map and the correspondence coefficient in that order.
