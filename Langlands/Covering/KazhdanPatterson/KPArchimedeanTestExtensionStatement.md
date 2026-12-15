# From archimedean tests to adelic cover tests

`KPArchimedeanTestExtensionStatement` concerns the adelic cocycle cover with finite coefficient group, open lifted levels at almost all places and local projections that are local homeomorphisms. Its full purely archimedean subgroup admits a finite-dimensional real Lie group atlas with the following property.

Fix Borel Haar measures on the cover and on this subgroup, and fix a finite-level subgroup `U` of the cover. For every smooth compactly supported complex function `f` on the archimedean subgroup there is a function `k` satisfying `IsCoverTestFunction` on the cover. For each complex Banach space and every right `U`-invariant function `u` into it, the integral of `k x • u x` on the cover equals the integral of `f a • u a.val` on the archimedean subgroup. The equality uses the total Bochner integral in Lean. It makes no integrability assertion for arbitrary `u`.

The construction uses multiplication by a small compact finite level inside `U`, extension from the resulting open product with the Haar ratio, and local descent through the projection to the infinite adelic points. It is intended for applying adelic smoothing results to archimedean integration on vectors fixed by `U`. The invariance level of `k` may be smaller than `U`.
