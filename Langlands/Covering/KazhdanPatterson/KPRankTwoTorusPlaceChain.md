# Moving a covered rank-two torus element one place at a time

The module `KPRankTwoTorusPlaceChain` proves the global step of the equivariance part of
Kazhdan–Patterson Theorem II.3.1 b) (*Metaplectic forms*, pp. 130–131). KP state the
equivariance of the residue under the covered group \(\tilde H_{n,\mathbb A}\) over the diagonal
matrices of \(n\)-th powers, and argue one place at a time: the residue is a Whittaker coefficient
of a factorizable vector, and each local component transforms under the local torus. The module
makes this reduction precise for an arbitrary function \(W\) on the adelic cover. It turns
equivariance under the single-place insertions \(j_v(y)\), assumed only on a region
\(|g_{00}/g_{11}|_v \le C_v\), into equivariance under every \(d\) in \(\tilde H_{n,\mathbb A}\)
between two points of the region. The local equivariance is an input (hypothesis `hloc`); this
module does not prove it.

Nothing here depends on the Hilbert symbol: the results hold for any rank-two adelic cocycle
data `D` over the tame linear levels, `RestrictedProductCocycleData (adelicTameLinearLevel …) …`.
\(\tilde H_{n,\mathbb A}\) is `kpPowerCenterPreimage D 0`, the covered torus is
`kpAdelicTorusPreimage D`, \(j_i\) is the single-place insertion `D.localEmbedding i`, and the
root norm \(|g_{00}/g_{11}|_v\) of a covered torus element is `kpRankTwoFiniteRootNorm D g v`.

## An abstract chain

Namespace `KPPlaceChain`, for a group \(E\), a function \(W : E \to \mathbb C\), factors
\(f : \iota \to E\), scalars \(\kappa : \iota \to \mathbb C\) and conditions \(R_i\) on \(E\):

* `iff_mul_prod_of_notMem`: if each \(R_i\) is unchanged by right multiplication by \(f(j)\) for
  \(j \ne i\), it is unchanged by right multiplication by the product of the \(f(j)\) over a list
  not containing \(i\). Proved by induction on the list.
* `apply_mul_prod_eq`: assume moreover that \(W(g f(i)) = \kappa(i) W(g)\) whenever \(g\) and
  \(g f(i)\) both satisfy \(R_i\). Let \(l\) be a list without repetitions such that \(g\) and
  \(g \prod_{i\in l} f(i)\) satisfy every \(R_i\) with \(i \in l\). Then
  \(W(g \prod_{i \in l} f(i)) = \prod_{i\in l}\kappa(i)\, W(g)\). The proof is by induction on
  \(l = i :: l'\). The point \(g f(i)\) satisfies \(R_j\) for \(j \in l'\), because \(R_j\)
  ignores \(f(i)\). It satisfies \(R_i\) because \(R_i\) ignores the factors of \(l'\) and the
  end point satisfies \(R_i\). So the step at \(i\) and the induction hypothesis from \(g f(i)\)
  apply. This is why the intermediate points stay in the region.

## Splitting off finitely many places

* `RestrictedProductCocycleData.exists_coverMap_eq_prod_mul_coverMap`: for a list \(l\) of
  places without repetitions and a restricted family \(b\) of local covers, there is a restricted
  family \(b'\) that is \(1\) on \(l\) and equal to \(b\) off \(l\) with
  \(\mathrm{coverMap}(b) = \prod_{i \in l} j_i(b_i)\cdot\mathrm{coverMap}(b')\). Induction on
  \(l\): remove the place \(i\) at the head by multiplying with the inverse of the single-place
  family `RestrictedProduct.mulSingle` at \(i\), whose image under the cover map is \(j_i(b_i)\).

## The root norm

* `kpRankTwoFiniteRootNorm_eq_of_eq_mul_coverMap`: the root norm at \(v\) of a covered torus
  element does not change under right multiplication by the image of a family that is \(1\) at
  \(v\). Both norms are read through `kpRankTwoFiniteRootNorm_eq_kpRankTwoLocalRootAbs`, and the
  component at \(v\) is the same.
* `norm_kpAdeleEval_div_eq_kpRankTwoFiniteRootNorm`: the root norm at \(v\) is the norm, in the
  completion \(K_v\), of the quotient of the values at \(v\) of the two diagonal entries of the
  adelic projection.
* `kpNumberFieldAdelicProjection_apply_eq_zero_of_ne`: the off-diagonal entries of the projection
  of a covered torus element vanish.

## Global equivariance

`apply_eq_mul_apply_of_forall_localPowerTorus`. Let \(W\) be a function on the adelic cover and
\(\chi\) a character of \(\tilde H_{n,\mathbb A}\) (for \(c = 0\)). Hypotheses:

* `hcomm`: \(\tilde H_{n,\mathbb A}\) commutes with the covered torus;
* `hχε`, `hgen`: \(W\) is genuine for a character \(\varepsilon\) of the \(n\)-th roots of unity,
  and \(\chi\) restricts to \(\varepsilon\) on the coefficients;
* `hWlev`, `hχlev`: \(W\) is right invariant under the lift of the product of the lifted levels
  away from a finite set \(T_0\) of places (`D.liftedLevelAway T₀`), and \(\chi\) is trivial on
  the part of that subgroup in \(\tilde H_{n,\mathbb A}\);
* `hloc`: at every finite place \(v\), \(W(g\, j_v(y)) = \chi(j_v(y))\, W(g)\) for every local
  element \(y\) over a diagonal matrix of \(n\)-th powers (`localPowerTorus D (.inl v)`) and every
  covered torus element \(g\) such that the root norms of \(g\) and of \(g\, j_v(y)\) at \(v\) are
  at most \(C_v\).

Conclusion: for covered torus elements \(h_1, h_2\) with trivial archimedean projection,
\(h_1 h_2^{-1} \in \tilde H_{n,\mathbb A}\) and root norms at most \(C_v\) at every finite place,
\(W(h_1) = \chi(h_1 h_2^{-1})\, W(h_2)\).

Proof. Write \(d = h_1 h_2^{-1} = \mathrm{coverMap}(b)\). Every component \(b_i\) lies over a
diagonal matrix of \(n\)-th powers (`mem_localPowerTorus_of_mem`), and the archimedean components
of \(b\) lie over the identity, because the archimedean projection of \(d\) is trivial. Let \(T\)
be \(T_0\) together with the finitely many places where \(b\) leaves the lifted level. Splitting
off \(T\) gives \(d = \prod_{i\in T} j_i(b_i)\cdot k\), where \(k\) lies in the lift of the
levels away from \(T_0\) (`D.mem_liftedLevelAway_iff`). Then \(k \in \tilde H_{n,\mathbb A}\), so
\(\chi(k) = 1\) and \(W(h_2 \prod_{i \in T} j_i(b_i) k) = W(h_2 \prod_{i\in T} j_i(b_i))\).
Since \(d\) is central in the torus, \(h_1 = h_2 \prod_{i\in T} j_i(b_i)\, k\). The abstract
chain applies with \(R_i(g)\): \(g\) lies in the covered torus and, if \(i\) is a finite place
\(v\), its root norm at \(v\) is at most \(C_v\). Right multiplication by \(j_j(b_j)\) with
\(j \ne i\) does not change \(R_i\) (`kpRankTwoFiniteRootNorm_eq_of_eq_mul_coverMap`). The step
at a finite place is `hloc`. At an archimedean place, \(b_i\) is the image of a root of unity
\(a\) (`NormalizedTwoCocycle.Extension.ext`), so \(j_i(b_i)\) is the coefficient \(a\)
(`D.localEmbedding_inl`), and the step is `hgen` together with `hχε`. The end point
\(h_2 \prod_{i \in T} j_i(b_i)\) has the same root norms as \(h_1\) at the places of \(T\),
because \(k\) is \(1\) there. Finally \(\chi(d) = \prod_{i\in T}\chi(j_i(b_i))\).
