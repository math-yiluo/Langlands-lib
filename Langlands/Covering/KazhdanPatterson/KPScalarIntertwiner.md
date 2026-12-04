# Genuine principal series vectors and intertwiners from scalar value functions

A vector \(f\) of the genuine principal series of a
`KPPrincipalSeriesCharacter` \(P\) (an inducing subgroup \(\Omega\) of
the covered diagonal torus \(\widetilde T\) with a genuine character
\(\omega\)) is a function on the cover \(\widetilde G\) of
\(\mathrm{GL}_{m+1}(F)\) with values in \(\mathrm{Ind}_\Omega^{\widetilde
T}\omega\). By `scalarValue_injective` (module
`Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeyl`) it is
determined by its scalar value function \(S_f(x)=f(x)(1)\). This module
characterizes the scalar value functions and builds intertwiners from
families of them. The standard intertwiners of Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.2) are defined by
their scalar values in this way. The constructions are internal to the
Library.

## Normalized induction from a character of a subgroup of the Levi

Let \(T=(U,M)\) be a closed semidirect triple of a locally compact group
\(G\), \(\Omega\le M\), \(\omega\) a character of \(\Omega\), and
consider the normalized induction, with trivial character on \(U\), of
\(\tau=\mathrm{Ind}_\Omega^M\omega\).

- `inducedScalar_mul`: \(f(a\,y)(1)=\delta^{1/2}(a)\,\omega(a)\,f(y)(1)\)
  for \(a\in\Omega\).
- `exists_inducedScalar_eq`: let \(S:G\to\mathbb C\) satisfy
  - \(S(uy)=S(y)\) for \(u\in U\);
  - \(S(ay)=\delta^{1/2}(a)\,\omega(a)\,S(y)\) for \(a\in\Omega\);
  - \(S(yk)=S(y)\) for \(k\) in an open subgroup \(K\).

  If the kernel of \(\delta^{1/2}\) is open in \(M\), then \(S\) is the
  scalar value function of a vector of the induced representation. The
  vector is \(x\mapsto\bigl(l\mapsto\delta^{-1/2}(l)\,S(lx)\bigr)\):
  - the torus function at \(x\) is covariant for \(\omega\) by the second
    condition;
  - it is invariant under the open subgroup
    \(\ker\delta^{1/2}\cap xKx^{-1}\) of \(M\);
  - the covariance \(f(umy)=\delta^{1/2}(m)\,\tau(m)f(y)\) uses that \(M\)
    normalizes \(U\) and the first condition;
  - right invariance under \(K\) is the third condition.

  The vector is built with the Library's
  `Induction.smoothFunctionOf` and
  `ClosedSemidirect.Character.normalizedFunctionOf`.

## Genuine principal series

For \(P\) as above, on the cover of \(\mathrm{GL}_{m+1}(F)\):

- `scalarValue_add`, `scalarValue_smul`: scalar values are linear in the
  vector.
- `scalarValue_mul`: \(S_f(a\,y)=\sqrt{\delta(a)}\;\omega(a)\,S_f(y)\) for
  \(a\in\Omega\), with \(\delta\) the modulus `kpTorusModulus` of the
  lifted upper unipotent group (`kpTorusHalfModulus` is its square root,
  module `Langlands.Covering.KazhdanPatterson.KPAbsoluteTorusCharacter`).
- `exists_scalarValue_eq`: a function \(S\) on the cover is a scalar
  value function \(S_f\) of the principal series of \(P\) if
  - \(S(uy)=S(y)\) for \(u\) in the lifted upper unipotent group
    `kpWhittakerSubgroup`;
  - \(S(ay)=\sqrt{\delta(a)}\,\omega(a)\,S(y)\) for \(a\in\Omega\);
  - \(S(yk)=S(y)\) for \(k\) in an open subgroup.

  The kernel of the half modulus is open because the cover is a
  nonarchimedean group.
- `exists_intertwiner_of_scalar`: let \(Q\) be a second inducing datum and
  \(A\) a map from the principal series of \(P\) to functions on the
  cover. Suppose that every \(A(f)\) is a scalar value function for
  \(Q\), that \(A\) is additive and homogeneous, and that
  \(A(\rho(y)f)(x)=A(f)(xy)\). Then there is an intertwiner \(I\) from
  the principal series of \(P\) to that of \(Q\) with
  \(S_{I f}=A(f)\). Linearity and equivariance of \(I\) follow from
  injectivity of scalar values.
- `exists_hasKPIntertwiningIntegral_smul`: suppose an intertwiner
  realizes the standard integral `HasKPIntertwiningIntegral` for a
  measure \(\mu\). Then some intertwiner realizes it for \(c\,\mu\),
  \(c<\infty\). Its scalar values are \(c\) times the old ones;
  integrability and the integral scale by `Integrable.smul_measure` and
  `integral_smul_measure`.
