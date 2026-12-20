# Translation by zero of a discrete series

For a connected group, `IsDiscreteSeriesOfParameter.isLimitOfDiscreteSeries` places a discrete series of parameter $\lambda$ among the limits with data $(t,\lambda,\Delta)$ for any positive system $\Delta$ making $\lambda$ dominant. This is the zero shift in `isLimitOfDiscreteSeries_iff_downwardTranslation`.

`GKModule.trivialLine` is the complex line with the identity compact action and zero Lie action. Its constant matrix coefficients have derivative zero. Its only subspaces are zero and the whole line. The vector $1$ is cyclic, of weight zero, and killed by every negative root space. The cyclic lowest weight theorem gives the required bottom weight condition. Tensoring on the right by this line preserves both actions under $x\mapsto x\otimes 1$.

For a module on which the enveloping center acts through $\chi$, every vector is in the generalized $\chi$-eigenspace with exponent one. In `isDownwardTranslation_zero` the finite Hilbert model of the line therefore gives back the whole module after tensoring and projecting. The discrete series formula identifies the required central action by `hasSpecifiedInfinitesimalCharacter_of_isDiscreteSeriesOfParameter`. The shift zero is integral and dominant, so the downward translation characterization gives the claim.
