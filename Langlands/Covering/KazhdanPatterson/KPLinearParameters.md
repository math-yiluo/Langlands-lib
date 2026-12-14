# Cuspidal parameters outside the finite test set

For the linear singleton terms of `KPInvariantSpectralExpansionStatement`, a class can contribute without belonging to the prescribed family. `KPLinearSupport r V A` asks for a realization of the class $A$ in rank $r+1$, trivial on the split centre, with a spectral system defined outside $V$. It imposes neither a condition at infinity beyond the split centre nor a local lifting condition.

`kpLinearParameters r V` assigns a family of Satake parameters to every positive-rank class. On this support it chooses a witnessing spectral system. Off the support it uses the all-ones tuple. `kpLinearParameters_apply` proves independence from the choice at every place outside $V$. Injectivity of `PositiveRankCuspidalClass.ofFixedRank` identifies the fixed-rank classes and `HasSpectralSystem.eigenvalues_eq` identifies the eigenvalues. In particular, `kpLinearParameters_prescribed` recovers the required parameters of every spherical index.

`kpLinearCoefficient_support` reduces the support condition for the coefficient of `KPLinearCoefficient` to the same condition on the fallback coefficient away from the prescribed classes. Each prescribed index itself witnesses support. The assertion holds even if the scalar inputs vary among presentations.

On the support, `KPLinearSupport.unitary` applies `kpUnitarySatakeParameter_of_splitCentre` to the realizing system at each outside place. `KPLinearSupport.isobaric` regards the same system as a system for the singleton datum by transporting across the rank equality and using `IsobaricData.hasSpectralSystem_ofCuspidal_of`. This extends the argument of `KPCuspidalSatakeParameters` to the full support. These results concern the parameters and leave convergence and the trace identity separate.
