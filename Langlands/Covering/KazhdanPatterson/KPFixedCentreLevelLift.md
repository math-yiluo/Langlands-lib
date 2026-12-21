# Lifting away from one place by fixed-level selection

`KPTraceCoverData.HasLiftOffPlace` asks for an actual member of a given family of subspaces of the automorphic Hilbert space. It must be genuine discrete with the specified full central character, lift to the given cuspidal realization at every finite place other than $b$, and have a nonzero elliptic star value at $b$. The latter condition by itself gives no character lift at $b$.

`HasIntegralSectorComparison.levelLift` proves this conclusion for distinct selected places $a,b$ under the following hypotheses.

* The integral sector comparison holds for the given family, finite set, linear components and measures. There are fixed-centre character lift targets at the selected places and the ordinary scalar characters have open kernel.
* The indicated power comparison tests exist away from $a$. At selected places other than $a,b$ assume `HasKPDetPowerTransfer`. The latter follows, for example, from coprimality of the degree with all integers from two through the rank.
* Two comparison pairs have nonzero linear traces at $a,b$ respectively. At $a$ the covering test has central average an inverse coefficient of the fixed target, and the covering Haar measure is also right invariant. At $b$ the covering test is the translated compact open indicator of an elliptic period.

The proof uses `HasIntegralSectorComparison.finiteTestLists` to retain the original family, counting individual multiplicity copies, and to obtain joint finiteness with test lists at the free places. Every local model is genuine by `kpTraceIsotypic` and its full central action comes from `HasKPCentralAction.finite_scalar`. Consequently `HasKPDetPowerTransfer.freeTrace` applies simultaneously to those models. Use `HasKPTraceRealization.levelSelector` and `HasKPFiniteTestLists.extract` to find one contributor matching the targets at all free places. The nonzero trace at $a$ forces the target there by `IsKPInverseCoefficient.equiv_of_trace`.

`globalLift_iff_target_equiv` identifies the resulting equivalences with the actual lift condition on the selected subspace. At places outside the finite set the comparison already gives lifting. At $b$ the coset lies over regular elliptic powers by the exponent-one case of the period property. The nonzero trace then gives the asserted star value by `hasKPEllipticStarValue_of_trace`. This argument makes no finiteness assumption with a free place unrestricted and proves no uniqueness of the subspace.
