# Weighted density under compact parabolic averaging

Let \(A\) be a finite-dimensional semisimple algebra in ultrametric normed
module coordinates over a characteristic-zero nonarchimedean local field, with
Borel measurable structures. Let \(e\) be an idempotent and suppose its Levi
algebra \(M=C_A(e)\) contains an ambient-regular point. Let the compact open
subgroup \(K\) give the Iwasawa factorization for the idempotent parabolic. Use two-sided
ambient unit Haar, Levi unit Haar and additive Haar on both algebras and on
\(U=eA(1-e)\). Give \(K\) the restricted ambient unit Haar.

`IdempotentParabolicWeightedDensityStatement` takes a locally integrable
Levi function \(\theta\) such that \(|\theta|\sqrt{|\eta_M|}\) is bounded
on every compact subset of \(M\). The functional pairing \(\theta\) with
the compactly averaged constant term has a locally integrable ambient
density \(r\) with pointwise bounds for \(|r|\sqrt{|\eta_A|}\) on all
compacts.

In coordinates \((Y,Z,k)\) the test is evaluated at \(k^{-1}(Y+Z)k\).
For ambient-regular \(Y\), an upper-corner unit conjugates \(Y+Z\) to \(Y\).
Thus the ambient discriminant weight
at the image is the Levi weight times \(|\det(\operatorname{ad}Y|_U)|\).
A compact constraint on the image and the compactness of \(K\) give compact
constraints on the Levi and upper-corner coordinates by projection. On such a
preimage, the weighted norm of \(\theta\) is bounded by the Levi compact
bound times the upper determinant. `idempotentParabolicVolume` pushes this
bound to a multiple of ambient additive Haar measure. Its positive determinant
weight on a conull set also gives absolute continuity of the unweighted
pushforward.

On each compact open region, `boundedWeightedPushforward` turns the
integral bound into an essential bound for a density of the parabolic
pushforward. Uniqueness on compact clopen tests identifies this density
with the locally integrable one from `idempotentParabolicAveragedDensity`.
The representative construction across a compact exhaustion then gives
pointwise weighted bounds while preserving the test integrals.

This implements the density comparison for the parabolic descent in
Harish-Chandra, *Admissible invariant distributions on reductive p-adic
groups*, AMS, 1999, Lemma 1.13 and Corollary 1.14, printed p. 10, as used
in Lemma 6.4, printed p. 38.
