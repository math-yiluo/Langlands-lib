# Compact regular models on the inducing fibre

Let `B` be a standard block shape for the archimedean general linear group over a number field. Write `Q` for its parabolic and `Y` for the kernel of `kpInfiniteBlockHeight`. Every continuous homomorphism `j` from a compact group `X` into `Q` has image in `Y`. Indeed, the norm of the additive height attains a maximum on `X`. At the square of a maximizing element the norm doubles, forcing the maximum to be zero. `kpCompactBlockInclusion` is the resulting homomorphism to `Y`.

Suppose `ρ` acts on a complex Hilbert space `F` and its restriction to `Y` acts isometrically with continuous orbits. Take `X` Hausdorff and second countable, with a weakly regular bi-invariant Borel probability `θ`. Assume a linear isometry `I` from `F` to `L²(X, E, θ)` with `E` finite-dimensional, such that for each `k` and `w`,

$$ I(\rho(j(k))w)(x) = (Iw)(xk) $$

for almost every `x`. Then `IsKPFibreSmoothing.of_compactBlocks` gives Hilbert–Schmidt smoothing on `Y` for every Haar normalization, using the matrix and inverse coordinates `kpInductionFibreCoordinates`. The inducing space itself can be infinite-dimensional.

The argument is derived from compact averaging. `HasHilbertSchmidtAverages.of_isometry` applies on the compact group via `kpCompactBlockInclusion`. The properness of the fibre coordinates follows from `exists_kpInfiniteBlockCoordinates` and `KPSplitInductionCoordinates.proper_fibre`, using the constant weight. In general `IsKPFibreSmoothing.of_averages` pulls the test back by a proper continuous map and uses `HasHilbertSchmidtAverages.integrated` on this compactly supported pullback.

`IsKPRapidAtLevel.of_regularBlocks` applies this to `IsKPRapidAtLevel.of_normalizedBlocks`. It retains the normalized block orbit, unitarity, commutation, and recovery assumptions at the given level. Its conclusion can be restricted to the shifts preserving a fixed central exponent by `IsKPRapidAtLevel.fixedCentre`. The argument requires the indicated compact model on the inducing space and does not construct it for an arbitrary inducing representation.
