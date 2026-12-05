# Test vectors supported near the Borel subgroup

The rank-one computation of the composite of two standard intertwiners
needs functions in the genuine principal series with prescribed support.
Their scalar values on the lower root subgroup of a simple root are cut off
to a small ball. This module constructs them for every inducing datum.

Let \(\tilde B\) be the preimage of the upper triangular matrices in the
cover (`kpBorel`), and \(K_N\) the principal congruence subgroup of level
\(N\) of \(\mathrm{GL}_{s+1}(\mathcal O)\) (`principalLevelSubgroup`).
`kpBorelLevelSet N` is the set \(\tilde B\tilde K_N\) of products of an
element of \(\tilde B\) and an element over \(K_N\). It is stable under
left multiplication by \(\tilde B\) and right multiplication by the
preimage of \(K_N\) (`mul_mem_kpBorelLevelSet_iff`,
`mul_mem_kpBorelLevelSet_iff_right`). The covered torus lies in
\(\tilde B\) (`torus_mem_kpBorel`).

## Lower root elements in \(\tilde B\tilde K_N\)

- The lower transvection \(e_{ba}(y)\) lies in \(K_N\) when
  \(v(y)\le v(\varpi)^N\). This is `transvectionUnit_mem_principalLevelSubgroup`
  (module `Langlands.Covering.KazhdanPatterson.KPSimpleCongruence`).
- `valuation_le_of_diagonalUnits_mul_transvectionUnit_eq`: conversely, let
  \(N\ge1\). If \(\mathrm{diag}(t)\,e_{ba}(y)=bk\) with \(b\) upper
  triangular and \(k\in K_N\), then \(v(y)\le v(\varpi)^N\). The proof
  compares the entries \((b,a)\) and \((b,b)\) of \(b^{-1}\,\mathrm{diag}(t)\,
  e_{ba}(y)=k\). The first lies in \(\varpi^N\mathcal O\) and the second
  is a unit (`mul_transvection_apply'` computes the product).
- `torus_mul_mem_kpBorelLevelSet_iff`: for \(N\ge1\), an element \(m\) of the
  covered torus times the lower power lift \(\tilde u^-(y)\) of the simple
  root \((i,i+1)\) lies in \(\tilde B\tilde K_N\) exactly when
  \(v(y)\le v(\varpi)^N\).

`continuous_kpTransvectionPowerLift_simple_symm`: the lower power lift is
continuous for the topology of the local splitting.
`exists_valuation_le_subset_of_mem_nhds_zero`: every neighbourhood of
\(0\) in \(F\) contains the ball \(\{v(y)\le v(\varpi)^N\}\) for some
\(N\).

## The test vectors

`KPPrincipalSeriesCharacter.exists_testVector`: for a function \(f\) in
the principal series there is \(N_0\) with the following property. For
every \(N\ge N_0\) some \(f_N\) satisfies
\[
S_{f_N}\bigl(m\,\tilde u^-(y)\bigr)=
  \begin{cases}S_f(m)&v(y)\le v(\varpi)^N,\\0&\text{otherwise,}\end{cases}
\]
for every element \(m\) of the covered torus and every \(y\in F\).

Proof. \(S_f\) is right invariant under an open subgroup \(K\). The lower
power lift is continuous, so \(\tilde u^-(y)\in K\) for
\(v(y)\le v(\varpi)^{N_0}\). Take \(N_0\ge1\). The function equal to
\(S_f\) on \(\tilde B\tilde K_N\) and \(0\) elsewhere has the left
covariance of scalar values under the unipotent radical and the torus. It
is right invariant under the open subgroup \(K\cap\tilde K_N\). So it is
the scalar value function of a vector of the principal series
(`KPPrincipalSeriesCharacter.exists_scalarValue_eq`). On
\(m\,\tilde u^-(y)\) it is \(S_f(m\,\tilde u^-(y))=S_f(m)\) when
\(v(y)\le v(\varpi)^N\), and \(0\) otherwise.
