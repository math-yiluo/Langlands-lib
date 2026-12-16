# Realizing a cover at a finite place

Fix a field isomorphism $e:F\simeq K_v$ with a finite completion of a number field containing a primitive $n$th root of unity. A `KPSectionPlaceEquiv` identifies a determinant-twisted cover over $F$ with the twisted presentation at $v$ of `KPTraceCoverData`. It specifies isomorphisms of the roots of unity and of the extensions, respecting the pairing, the coefficient character, projection to the linear group and inclusion of the roots of unity.

For characteristic zero $F$, `map_star` follows by applying `kpTwistedStarMap_ringEquiv` to these compatibilities. For bicontinuous $e$, `continuousEquiv` uses `continuous_cover_equiv_of_projection` to obtain a topological group isomorphism for any two local splitting topologies.

## Existence

`exists_kpSectionPlaceEquiv` assumes that $e$ is bicontinuous, the rank is at least two, and the local cocycle comes from the Steinberg construction with either the arithmetic Hilbert pairing or its inverse. As in `KPCompletionLiftReduction`, start with the map on roots of unity induced by $e$. Compose it with inversion in the arithmetic case so that the resulting map $\mu$ carries the local pairing to the Weil convention at $v$.

Compose the prescribed kernel character with the Steinberg kernel map induced by $e^{-1}$ on the source and $\mu$ on the target. Naturality of the defects shows that this character satisfies the required relation at $v$. Transport the faithful coefficient character by $\mu^{-1}$. Then `kpTraceCoverDataExistence` realizes both characters at the chosen place. Applying `twistedCoverEquiv` to the resulting kernel character equality supplies the extension isomorphism, including its compatibility with the projection and with $\mu$.
