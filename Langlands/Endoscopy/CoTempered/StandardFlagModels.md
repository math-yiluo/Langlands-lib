# Recognizing standard maximal types by separating flags

Let \(D\) be a rational realization over a nonarchimedean local field,
with relative simple roots \(\Delta\). `StandardFlags` takes a finite
family of subgroups \(P_i\) with classical Levi coordinates and dynamic
models. Each defining cocharacter must factor through the chart torus,
and its dynamic parabolic must contain the minimal standard parabolic.
There are two more requirements. For each \(i\) there must be a point
\(g_i\) belonging to \(P_j\) exactly when \(j\ne i\), and the number of
indices must be at least \(|\Delta|\). The latter bound follows from a
sufficiently large index set by `root_card_le_rank`, which applies the
central directions formula for the full set of simple roots.

## Proof of the criterion

By `relativeRootSignInclusions`, containment forces nonnegative pairing
with every simple root. The vanishing set of the weight is therefore a
standard face \(J_i\). `standardCocharacter` identifies the three dynamic
subgroups with the parabolic, Levi and radical attached to that face.
The point \(g_i\) certifies properness. This gives `atFace`.

For a point \(g\), choose a simple-root subset of minimum cardinality
whose standard point parabolic contains \(g\). Such a subset exists
because the full set gives the whole group. By `standardParabolic_inter`,
intersecting with any other such subset preserves membership, so the
chosen subset is least. Conversely, every superset works by monotonicity.

The least subset for \(g_i\) lies in each \(J_j\) for \(j\ne i\), but
has some element \(a_i\) outside \(J_i\). These elements are pairwise
distinct. The cardinality bound then makes \(i\mapsto a_i\) a bijection
onto \(\Delta\), including when both sets are empty. Thus \(J_i\) is the
complement of the singleton \(\{a_i\}\), and these faces exhaust all
maximal proper subsets. `coatomModels` transports the models along the
resulting face equalities for use in `RationalParabolics`.
