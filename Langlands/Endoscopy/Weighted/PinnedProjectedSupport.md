# Exclusion of auxiliary contributions by projection

This is a conditional form of the vanishing argument of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.1 p. 158. It uses the [integral torsion test](DiagramIntegralSupport.md) at the main endoscopic point. In particular, a noncompact point fails this test. No assumption is made that the main point admits a rational match in the twisted group.

`Projects` asks for a homomorphism between the endoscopic groups taking the lifted point to the original one and extending to the two integral models. Under commutativity of the original point's geometric centralizer, `supported_of_lift` projects a successful test. Hence a failed test excludes every such lift.

`ProjectedRows` is imposed at each node of the stable tower. At an attained height, the translated coefficient row either misses the unit or is the character multiple of a regular lifted row with the stated projection and inertia data. There is no requirement of a single translate. Assuming the pinned torsion coordinates theorem, `exclude_rows` converts these geometric conditions into `FullExclusionAt` via [pinned exclusion](PinnedIntegralSupport.md). `zero` then gives individual vanishing of the endoscopic and transferred sums. It uses the auxiliary central averages followed by stable subtraction on one side and the original exclusion on the other.

`presentation` supplies the pointwise hypothesis in [the regular family statement](FullRegularLaurent.md) from separate hypotheses on the two branches. The expansion and local Lie models are required on the integral branch. The main inertia data and projected rows are required on the other branch. This separates the support calculation from existence of the compact expansions.
