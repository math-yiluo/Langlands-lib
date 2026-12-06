# Projection from an iterated base change of a group scheme

For maps \(V \xrightarrow{j} U \xrightarrow{b} S\) with composite \(c\),
`StarActionFiniteStage.groupTowerIsoOf_inv_projection` identifies the two
projections from the iterated base change of a group scheme over \(S\) to
the original group scheme. Applying the inverse tower isomorphism and then
projecting along \(c\) agrees with projecting first along \(j\) and then along
\(b\). After substituting the equality of base maps, the identity is
`baseChangeCompIso_inv_fst`.
