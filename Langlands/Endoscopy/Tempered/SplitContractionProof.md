# Growth and contraction along the principal torus

`Langlands.Endoscopy.SplitBC.splitContraction` proves
[`SplitContractionStatement`](SplitContractionStatement.md) for the split
symplectic and odd special orthogonal groups. Write \(U\) for the upper
unipotent group and \(P\) for the opposite Borel. The proof uses the given
exponential chart \(e\), compact open additive subgroup \(L\) of the Lie
algebra and torus homomorphism \(a\). The triangular criteria are assumed
on one neighborhood of zero, uniformly in the torus parameter.

## Choosing the sequence and the bounds

Use the entrywise maximum norm and write \(D(r)\) for the closed ball
of radius \(r\) about zero. Openness at zero and compactness give
\(\delta>0\) and \(A\ge 1\) with \(D(\delta)\subseteq L\subseteq D(A)\).
Since `scaledSubgroup L t` tests membership of \(t^{-1}M\) in \(L\),
for every \(t\in F^\times\) we have
\[
 D(\delta |t|)\subseteq tL\subseteq D(A|t|).
\]
Choose \(s\in F^\times\) with \(0<|s|<\min(1,\delta/A)\) by nontriviality
of the norm. Put \(q=|s|\) and \(t_k=s^k\), so \(t_k\to 0\).

Write \(T_t=\operatorname{Ad}(a(t))\), using `adjointAction`.
For \(|t|\le 1\), `PrincipalAction` gives
\[
 \|T_t^{-1}M\|\le |t|^2\|M\|\quad(M\text{ strictly upper triangular}),
 \qquad
 \|T_t M\|\le\|M\|\quad(M\text{ lower triangular}).
\]
Indeed, the exponent for inverse conjugation is \(2(j-i)\ge 2\) at
\(i<j\). For forward conjugation it is \(2(i-j)\ge 0\) at \(j\le i\).
For unrestricted \(M\), ultrametric submultiplicativity
(`UltrametricMatrix.norm_mul_le`) gives \(\|T_s M\|\le B\|M\|\) with
\(B=\|a(s)\|\,\|a(s)^{-1}\|\). Set \(C=\max(A,BA)\). This gives the
claimed outer lattice bound for all \(t\), and
\(T_s(t_{k+1}L)\subseteq D(Cq^k)\).

## Comparing successive levels

Put \(E_k(M)=a(t_k)e(M)a(t_k)^{-1}\). Consider any open subgroups
\(K_k\) satisfying \(K_k=E_k(t_kL)\) for all sufficiently large \(k\).
Eventually the entire ball \(D(Cq^k)\) lies in the chart source and in
the neighborhood of both triangular criteria. We work at such levels,
including their successors. Whenever both arguments are in the chart,
conjugation equivariance of the matrix exponential, the second identity
of [`exponentialSupport`](ExponentialSupportProof.md), gives
\[
 E_{k+1}(M)=E_k(T_s M).
\]

* For \(u=E_k(M)\in K_k\cap U\) with \(M\in t_kL\), the upper criterion
  makes \(M\) strictly upper triangular. Then
  \(\|T_s^{-1}M\|\le q^2 A q^k\le\delta q^{k+1}\), so
  \(u=E_{k+1}(T_s^{-1}M)\in K_{k+1}\).
* For \(p=E_{k+1}(M)\in K_{k+1}\cap P\) with \(M\in t_{k+1}L\),
  the lower criterion gives \(\|T_s M\|\le A q^{k+1}\le\delta q^k\).
  Thus \(p=E_k(T_s M)\in K_k\).
* For \(u=E_{k+1}(M)\in K_{k+1}\cap U\) with \(M\in t_{k+1}L\),
  the unrestricted bound gives \(\|T_s M\|\le Cq^k\). Applying the upper
  criterion to \(u=E_k(T_s M)\) shows that \(T_s M\) is strictly upper
  triangular. This gives coordinates at level \(k\) for the next upper
  factor, even when those coordinates lie outside \(t_kL\).

## Exhaustion and cofinality

Fix \(u\in U\). The matrices \(a(t_j)^{-1}u a(t_j)\) tend to the
identity entrywise. The diagonal stays equal to one, the entries below
it vanish, and each entry above it acquires a positive power of \(t_j\).
The embedding of the group into the matrix space gives convergence in
the group. By continuity of the inverse chart, choose one \(j\) for which
this conjugate is in the chart target and its logarithm \(M\) satisfies
the triangular criteria. Then \(u=E_j(M)\), so \(M\) is strictly upper
triangular. For all sufficiently large \(k\),
\[
 \|T_{t_k}^{-1}M\|\le q^{2k}\|M\|\le\delta q^{j+k},
\]
since \(q^k\|M\|\to 0\) and \(\delta q^j>0\). Thus
\(u=E_{j+k}(T_{t_k}^{-1}M)\in K_{j+k}\) at every sufficiently late level.

Finally, fix an open subgroup \(H\). Continuity of \(e\) at zero and
\(e(0)=1\) imply that eventually \(D(Aq^k)\) lies in the chart source
and maps into \(H\). Every \(p\in K_k\cap P\) then has the form
\(E_k(M)\) for a lower triangular \(M\in t_kL\). Since
\(\|T_{t_k}M\|\le\|M\|\le A q^k\), we obtain \(p=e(T_{t_k}M)\in H\)
uniformly in \(p\).
