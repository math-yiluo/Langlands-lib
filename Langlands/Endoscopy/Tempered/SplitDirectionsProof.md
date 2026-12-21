# Computing the torus weights and the two phases

`Langlands.Endoscopy.SplitBC.splitDirections` proves
[`SplitDirectionsStatement`](SplitDirectionsStatement.md). The proof
combines the pinned element of
[`SplitPinnedStatement`](SplitPinnedStatement.md) (proved as
`splitPinned`) with the exponential support criterion of
[`ExponentialSupportStatement`](ExponentialSupportStatement.md) (proved as
`Langlands.Endoscopy.Tempered.exponentialSupport`). Indices run from \(0\)
to \(N-1\), where \(N\) is \(2n\) or \(2n+1\) (`size`), and \(i^*=N-1-i\)
is the index reflected about the antidiagonal (`Fin.rev`).

## Closedness and local constancy

The subgroup \(U\) is the preimage of the closed upper unitriangular group
(`UpperUnipotent.isClosed`) under the inclusion into the ambient general
linear group. The subgroup \(P\) is the preimage of the lower triangular
matrices, a closed set by `isClosed_setOfPred_blockTriangular`, under the
continuous map to matrices.

By `whittaker_val`, the value of the pinned character \(\chi\) at \(u\) is
\(\psi\) applied to the sum of the adjacent entries
\(u_{i,i+1}\), \(0\le i<n\). This sum is a continuous function of \(u\).
The complex character \(\psi\) is locally constant on the nonarchimedean
field \(F\) by `isLocallyConstant_of_continuous_addChar`. Hence the
composite into \(\mathbb C\) is locally constant. Local constancy descends
to \(\chi\) with values in \(\mathbb C^\times\) because
\(\mathbb C^\times\to\mathbb C\) is injective (`IsLocallyConstant.desc`).

## The principal torus action

The homomorphism \(F^\times\to(F^\times)^n\) (`parameters`) sends \(t\) to
the parameters \(t^i/t^{i^*}\), \(0\le i<n\). The weight at an index
\(i\ge n\) of the diagonal torus (`weight`) is the inverse of the
parameter at \(i^*\), that is \((t^{i^*}/t^{i})^{-1}=t^i/t^{i^*}\). In odd
size the middle index satisfies \(i=i^*\), and its weight \(1\) equals
\(t^i/t^{i}\). So every position \(i\) carries the weight \(t^i/t^{i^*}\)
(`parameter_weight`). Composing with `diagonal` and restricting the
codomain to the group gives \(a\). The diagonal matrices lie in the group by
the second clause of `torusStatement`, and \(a(t)\) lies in the torus by
construction.

Conjugation by a diagonal matrix multiplies entry \((i,j)\) by the ratio
of its \(i\)th and \(j\)th diagonal entries. Since
\(i+i^*=j+j^*=N-1\), this ratio is
\[
  \frac{t^i}{t^{i^*}}\cdot\frac{t^{j^*}}{t^{j}}=\frac{t^{2i}}{t^{2j}},
\]
which is `PrincipalAction` (`principal`). The scalar is nonzero and equals
\(1\) on the diagonal. Consequently, \(g\) is upper unitriangular, or lower
triangular, exactly when \(a(t)ga(t)^{-1}\) is (`upper_iff`,
`lower_iff`). On the adjacent entry \((i,i+1)\), \(i<n\), the scalar is
\(t^{-2}\) (`adjacent`).

## The opposite element

Take \(g\) in the torus and \(Y=g\bigl(\sum_i f_i\bigr)g^{-1}\) from
`splitPinned`, where \(f_i\) are the negative simple vectors
(`negativeSimple`). The first clause of `splitPinned` puts \(Y\) in the Lie
algebra; call this element \(X\). Write \(g\) as the diagonal matrix of
parameters \(s\). The lemma `diagonal_semiconj_rootVector` at \(s^{-1}\)
says that conjugation by \(g^{-1}\) multiplies the positive root vector
\(e_i\) by the simple root value \(\alpha_i(s^{-1})\). The diagonal matrices
are symmetric, so transposing this identity shows that conjugation by
\(g\) multiplies \(e_i^{\mathsf T}\), hence \(f_i\), by the same unit. Thus
\(X=\sum_i c_i f_i\) with \(c_i=\alpha_i(s^{-1})\ne 0\) (`coefficients`).

## One neighborhood for every \(t\)

The proof installs on \(F\) the complete ultrametric normed field structure
`LocalGalois.localNormedField`, and applies `exponentialSupport` in
dimension \(N\). This gives three facts: the analytic exponential of a
nilpotent matrix is its finite exponential, and a neighborhood of zero in
matrices on which \(\exp M\) is upper unitriangular, resp. lower
triangular, exactly when \(M\) is strictly upper, resp. lower, triangular.
Pull this neighborhood back to the Lie algebra along the continuous
inclusion and intersect it with the open source of \(e\), which contains
zero. The resulting neighborhood is chosen before \(t\) enters.

Fix \(M\) in it and \(t\in F^\times\), and put \(z=a(t)e(M)a(t)^{-1}\).
Since \(e(M)\) has matrix \(\exp M\), the support criterion applies to
\(e(M)\). Then `upper_iff` and `lower_iff` move it to \(z\). This proves
both membership equivalences.

## The two phases

Suppose \(z=u\) with \(u\in U\). Then \(M\) is strictly upper triangular.
The last clause of `splitPinned` gives \(M^N=0\) and the pinned trace
identity
\[
  \operatorname{tr}(MX)=\sum_{i<n}M_{i,i+1}.
\]
Nilpotency identifies \(\exp M\) with the finite exponential
`IsNilpotent.exp M`, whose first superdiagonal agrees with that of \(M\)
(`Pinned.exp_entry`). The adjacent entries of \(u\) are therefore
\(t^{-2}M_{i,i+1}\). By the trace identity and cyclicity of the trace,
\(\chi(u)=\psi\bigl(t^{-2}\operatorname{tr}(XM)\bigr)\). Inversion negates
the argument of \(\psi\), which gives
\(\chi(u)^{-1}=\psi\bigl(-t^{-2}\operatorname{tr}(XM)\bigr)=\alpha_t(M)\)
by the definition of `inversePhase` (`upper_phase`).

Suppose \(z\in P\). Then \(M\) is lower triangular. Each \(f_i\) is a scalar
multiple of the transpose of
\(e_i=E_{i,i+1}-E_{(i+1)^*,i^*}\). The last symplectic root omits the
second term. Hence \(\operatorname{tr}(f_iM)\) is a combination of
\(M_{i,i+1}\) and \(M_{(i+1)^*,i^*}\). Both entries lie strictly above the
diagonal and vanish. So \(\operatorname{tr}(XM)=0\) (`lower_trace`) and
\(\alpha_t(M)=\psi(0)=1\).
