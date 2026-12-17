# Finite Hecke sections for a family of odd powers

`IsPowerSectionFamily` collects restricted tensor pairs indexed by a local
choice and a power index $i$. The complex factors are prescribed at power
$2i+1$. The finite factors are independent of $i$ and vary with the local
choice only at one place $v$. At $v$ each side has a common right level.
These assumptions are designed for the product and translation hypotheses
in the spectral moment formula.

`levels` applies the common finite tensor level theorem at $i=0$.
The lemmas `linear` and `cover` construct sections on arbitrary local
Schwartz–Bruhat tests. They return the original global tensors on the
selected inputs and satisfy both the finite translation formula
`IsSectionExtension` and the product conditions `HasSectionProducts`.

For the linear group, the finite completion chart identifies a local matrix
in the group scheme with the corresponding single-coordinate element in
the restricted product. For the cover, the twisted finite place embedding
passes through the local restricted product coordinate. After changing
coordinates, the section projects the test to the inverse coefficient
character. This projection fixes the prescribed inputs by their covariance.

For arbitrary inputs the single-place change lemma supplies a restricted
tensor and a finite level. For selected inputs the factorization into
archimedean powers and finite factors uses the common level above.
Stationarity identifies the finite tensors for every $i$ with those at zero.
