# Finite-place scalar slices of star-induced sections

Let \(j_v\) be the insertion of the local Kazhdan–Patterson cover at a finite
place \(v\) into the adelic cover. The inducing character
`kpFinitePlaceStarSliceCharacter` transports the local maximal commutative
subgroup to the local cover and restricts the adelic star character along
\(j_v\).

`KPFinitePlaceStarSlicesStatement` identifies its restriction to the center of
the local covered torus with `kpFinitePlaceAdelicCenterCharacter`. It also
realizes \(y \mapsto F(j_v(y)g)\) as the scalar value of a vector of the
associated normalized principal series for each star-induced section \(F\)
and every adelic cover element \(g\).

The central character identity follows from agreement of the star and
adelic inducing characters on the adelic power center. The star induction
law gives the slice's lifted unipotent invariance and torus covariance,
using the equality of the local and adelic Borel half moduli. Pulling back
the finite-level neighborhood along \(k \mapsto g^{-1}j_v(k)g\) gives an
open subgroup of right periods for the slice. The scalar realization lemma
`KPPrincipalSeriesCharacter.exists_scalarValue_eq_of_rank` then constructs
the local vector. This is the one-place scalar realization used in the
adelic tensor description in Kazhdan and Patterson, *Metaplectic forms*,
§II.1, pp. 109–112.
