# Enlarging levels and applying elimination in the rank induction

Arthur, *A stable trace formula III*, §5, p. 72, enlarges the set of places by inserting an unramified unit. The application to the full spaces in §9, pp. 128–129, uses the minimal Levi case of Corollary 5.2 and sums the individual comparisons (9.1) and (9.2) at a radius. This module gives a conditional version of this passage for the projected discrete tests, including the use of §4 only on restricted spaces.

## Compatibility and spanning

For a refinement $L\to M$ with the same outside levels, `Refines.enlarge` inserts the prescribed units. The adelic extension is unchanged component by component. Consequently both the difference and the quasisplit residual at a fixed parameter are unchanged (`differenceSliceAt_enlarge`, `stableSliceAt_enlarge`).

`DiscreteDomain.Model.ExtendsRows` requires each regular stable orbital sum after enlargement to be a finite linear combination of the original sums on the projected tests. The condition holds if each sum either vanishes or factors as an original sum times a scalar, by `ExtendsRows.of_factor`. Given the identification of both stably null spaces with their regular stable kernels, evaluating the span at an unstable test gives zero. Thus enlargement preserves instability.

`TransportAt` takes the strip, action and estimate data of `SeparationAt` with `Transports` in place of `ActsOn`. It needs ordinary scalar realizations and compatible choices of matching lifts. It does not require vanishing on the lower transfer kernels. `TransportAt.separation` supplies that part from `NullThrough` via `Transports.actsOn`.

In `Radii.difference_of_cover` the preimages of the allowed product spans under the various enlargements must span the whole test space. In `vanishes_of_cover` their intersections with the original unstable space must span that unstable space. For each member of this family we require the local expansions and Fourier hypotheses of `SliceElimination`, and `TransportAt` only on its restricted space. For the second comparison we also require the regular kernel identifications and `ExtendsRows`. Apply the product theorem on the enlarged tests and pull the result back using invariance of the slice. Linearity places the entire span in the kernel of the appropriate slice form.

## Application to the elliptic sum

`Radii.StableCover` and `DifferenceCover` quantify the data above at a given radius and source level. They use small types for the real multiplier space, finite group, index of enlargements and block sets. The local factor spaces may live in another universe. `AuxiliaryCovers` requires stable covers at every proper target model of the diagram at every nonnegative radius. By `StableCover.vanishes` this supplies `AuxiliaryStep`. Its rank induction supplies `NullThrough` at every rank, so no lower nullity hypothesis remains in the weighted formulas.

`AuxiliaryCovers.weighted_slice` and `weighted` take a stable cover for a quasisplit source or a difference cover otherwise. Applying `AuxiliaryStep.weighted_slice` and `weighted` then gives the elliptic `HasSum` identities for any grouping of the infinitesimal parameters and for `discreteAt` itself. The terms are the evaluations on geometric stable quotient classes of `OrbitalIdentity`, weighted by the diagram's $\iota$ factors. A matching lift at every proper class, relevance of the quasisplit principal datum and unit weight on self classes are explicit inputs.

These implications do not construct the diagram, matching data or analytic covers. In particular the multiplier estimates and the local expansions must still be justified for the test spaces in an application. Coverage of the full source space here is an input beyond the general two-place conclusion of Corollary 5.2.
