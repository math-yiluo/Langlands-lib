# Compact type bounds on real orbital quotients with Haar lines

`CompactTransfer.Real.KSpaceCompactImageStatement` relates the two uniform bounds for a real K-space in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.5, p. 464, to the simultaneous image description of I.4.11, pp. 95–96. It gives an equivalence under the image hypothesis and includes the resulting cuspidal image criterion.

## Tests and compact types

Fix `K : MW.KSpace`, orbital data `C` for its components, and a `GeometricTransfer.KDiagram C` denoted by $Z$. The K-space indexes a family of inner forms. The compact subgroups used for finiteness are chosen separately. `Choice` gives a maximal compact subgroup of the group of real points. Choose one per source component and one on the group **upstairs** in each auxiliary extension at the top indices of $Z$.

* `component` uses `ArchTest.source`, the smooth compactly supported functions in the rational chart of the twist. Source type bounds are finite sets of types tagged by component. The left and right isotypic conditions of `HasTypes` are imposed in each component.
* `target` uses `ArchIntegrals.aux`, smooth functions transforming by the inverse central character of the supplied stable data with support over a compact set downstairs. Its kernel is the intersection of the kernels of the normalized stable orbital forms of `RealStable.orbital`. A bounded stable class admits a representative with the indicated left and right types.

The analytic data include the models, measures, orbital convergence and stable representatives used in the real orbital quotients. Given continuous linear maps $L_z$ from the invariant quotient to the respective stable quotients, `transfers` composes them with projection from raw tests. `projectTest` also restores the common source Haar line by the inverse of `KOrbital.testCoord`. `SourceBound` means that such a measured class has a representative of the indicated types. `TargetBound` reads the stable classes in the Haar coordinates of the individual data.

## Equivalent bounds

Assume `Z.MeasuredImage L`. Thus measured transfer is injective, its image consists of tuples with a unique extension satisfying the diagram equations, and it maps the cuspidal subspace onto `Z.measuredCuspidalTarget`.

On raw tests `Control` says that compact-finite tests have compact-finite transfers, that the target bounds can be chosen uniformly from a source bound, and that given target bounds one can replace a test by a uniformly bounded test preserving all of its transfers.

The equivalent condition `BoundedImage` has a forward bound on measured classes. In the reverse direction, for each family of target bounds there is one source bound such that both criteria below hold for every tuple satisfying those target bounds.

1. The tuple has a unique simultaneous extension exactly when it has a unique measured source class satisfying that bound and transferring to it.
2. The tuple belongs to the cuspidal target exactly when it has a unique such cuspidal source class.

Uniqueness here concerns classes. The test representing a class may vary. The equivalence applies to any family of maps satisfying the indicated image hypothesis. It does not supply orbital matching, prove the image hypothesis, or assert that all tuples are transferable.
