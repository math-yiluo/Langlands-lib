# A local trace criterion for all complex convolution powers

`HasKPSectionPowerTraceComparison` allows a prescribed power index $d$ at all complex places. In `HasArchPowerFactors` this means $d+1$ convolution factors, so index one gives the convolution square. As for `HasKPSectionTraceComparison`, the two trace measures may depend on the assembly.

The main additional point in the geometric argument is that every complex linear factor is invariant under scalar $n$th roots of unity. In `kpSection_linearPower_scalar_all` the scalar becomes a unitary matrix in the complex model. `BiUnitary.powers` supplies left invariance for all convolution powers of the radial source.

`HasKPSectionPowerTraceComparison.rational` starts from an assembly of index $d$, makes the isolating cut and uses trace comparison at the same index with the modified auxiliary family. The original and modified tests agree away from the cut, in particular at every complex place. Scalar invariance gives isolation, and positivity at the prescribed detection radii gives calibration for the modified assembly. The tensor trace extraction theorem now gives matching for a nonzero invariant orbital measure at the distinguished place. `KPSectionPlaceEquiv.match_of_powerTraceComparison` applies weak approximation in the auxiliary window to obtain star matching for the original tests on the full regular-power locus.
