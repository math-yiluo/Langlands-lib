# Unitarity of the compact action on normalized induction

Let \(K\) be the maximal compact subgroup of a real reductive group, \(P\) a
parabolic pair, \(\sigma\) a Hilbert representation of its inducing Levi, and
\(\nu\) a complex parameter. `NormalizedInductionCompactUnitaryStatement` says
that each \(k\in K\) preserves the Hilbert inner product on the normalized
induction of \((\sigma,\nu)\). The compact action is unitary for every \(\nu\).

The compact-picture inner product is defined by integration over \(K\) with
probability Haar measure. The norm in Knapp, *Representation Theory of
Semisimple Groups* (1986), Chapter VII, §1, (7.2), p. 168, gives the
compact-picture construction behind this result. Left translation preserves
that norm by Haar invariance.

The proof `normalizedInductionCompactUnitary` identifies restriction of a
translated smooth section with composition by \(z\mapsto k^{-1}z\) in
\(L^2(K)\). The composition map is a linear isometry by measure preservation,
so the induced action preserves norms on the embedded smooth sections.
Continuity extends the norm identity to their Hilbert closure.
`LinearMap.norm_map_iff_inner_map_map` then gives the inner product identity.
