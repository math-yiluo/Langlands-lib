# Rational diagonal tuples in the power center

This module collects three facts about tuples of a number field \(K\)
used when a global element of the diagonal torus of a
Kazhdan–Patterson cover of \(\mathrm{GL}_r\) has to be written through
coroot lifts.

## Coroot decomposition of a tuple with trivial product

For a commutative group \(G\), `kpCorootTuple i j x` is the tuple with
\(x\) at \(i\), \(x^{-1}\) at \(j\) and \(1\) elsewhere (for \(i\ne j\)).
`prod_erase_kpCorootTuple` shows that a tuple \(t\in G^r\) with
\(\prod_k t_k=1\) equals
\[
t=\prod_{k\ne j_0}\texttt{kpCorootTuple}\ k\ j_0\ (t_k)
\]
for every index \(j_0\). At a coordinate \(m\ne j_0\) only the factor
\(k=m\) contributes, giving \(t_m\); at \(j_0\) the product is
\(\prod_{k\ne j_0}t_k^{-1}=t_{j_0}\) because the total product is
trivial.

## Kummer descent from the ideles

`exists_pow_eq_algebraMap_of_unitEmbedding_mem` reads off, from an
\(n\)-th root \(u\) in the ideles of the principal idele of
\(x\in K^\times\), the \(n\)-th root \(u_v\) of \(x\) in each finite
completion \(K_v\).
`mem_range_powMonoidHom_of_unitEmbedding_mem` then applies
`Langlands.Global.Arithmetic.LocalGlobalUnitPowers.exists_pow_eq_of_eventually_pow`:
if \(K\) contains a primitive \(n\)-th root of unity (and \(n\ne 0\)),
an element of \(K^\times\) that is an \(n\)-th power in \(K_v\) for
almost all finite places \(v\) is an \(n\)-th power in \(K^\times\).
So an element of \(K^\times\) whose principal idele is an \(n\)-th
power in the ideles is an \(n\)-th power in \(K^\times\).

## Rational tuples in the scalar power subgroup

`torusScalarPowerSubgroup c n r` (module
`Langlands.Covering.KazhdanPatterson.KPTorusCenterDecomposition`)
consists of the tuples \(t\) for which there is a scalar \(\delta\)
with \(t_j/\delta\) an \(n\)-th power for every \(j\) and
\(\delta^{\,e}\) an \(n\)-th power, where \(e=r-1+2rc\).

`exists_pow_eq_of_unitEmbedding_mem_torusScalarPowerSubgroup`: let
\(K\) contain a primitive \(n\)-th root of unity, \(n\ne 0\), and let
\(t\in(K^\times)^r\) have \(\prod_k t_k=1\) and principal ideles in
`torusScalarPowerSubgroup c n r` for the ideles. Then \(t=b^n\) for
some \(b\in(K^\times)^r\).

Proof. Write \(P\) for the \(n\)-th powers of \(K^\times\) and fix an
index \(j_0\) (for \(r=0\) there is nothing to show). By Kummer
descent it suffices to check membership of the principal ideles in
the \(n\)-th powers of the ideles:

- \(t_j/t_{j_0}\in P\), since its idele is
  \((t_j/\delta)/(t_{j_0}/\delta)\);
- \(t_{j_0}^{\,e}\in P\), since its idele is
  \((t_{j_0}/\delta)^e\,\delta^e\);
- \(t_{j_0}^{\,r}\in P\), since
  \(\prod_j t_j/t_{j_0}=t_{j_0}^{-r}\) by \(\prod_j t_j=1\).

As \(t_{j_0}=(t_{j_0}^{\,e})^{-1}\,(t_{j_0}^{\,r})^{1+2c}\) (the
exponents satisfy \(-e+r(1+2c)=1\)), \(t_{j_0}\in P\), and then
\(t_j=(t_j/t_{j_0})\,t_{j_0}\in P\) for every \(j\).
