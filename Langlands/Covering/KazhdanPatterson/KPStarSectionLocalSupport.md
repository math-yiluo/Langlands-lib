# Local support of spherical vectors on the covered torus and power Selmer conditions

This module supplies the local input for the finiteness of the sums over the rational torus in
the Whittaker coefficients of Kazhdan–Patterson Eisenstein series (Kazhdan and Patterson,
*Metaplectic forms*, Publ. Math. IHES 59 (1984), §II). Let \(v\) be a tame finite place and
\(H_v\) a maximal commutative subgroup of the covered torus with
\(\tilde K_v \cap \tilde H_v \le H_v\) (notation below). If a rational torus element does not
annihilate the function `kpLocalSphericalVector` of \(H_v\) and a character, then it satisfies, at
\(v\), the local conditions defining the power Selmer group `powerSelmer K n S` (module
`PowerSelmerFinite`).

Notation: \(E_v\) is the local extension `(D.localCocycle v).Extension`, with projection \(q_v\)
to \(\mathrm{GL}_r(K_v)\); \(\tilde H_v\) = `kpLocalTorusPreimage D v` is the covered torus
(the preimage of the diagonal matrices); \(\tilde K_v\) = `D.liftedLevel v` is the lifted level.
For a subgroup \(H \le \tilde H_v\) and a character \(\chi\) of \(H\), the function
`kpLocalSphericalVector D hA v H χ` of module `KPLocalSphericalVectors` chooses a factorization
of each element of \(H U_v \tilde K_v\) and is extended by zero off that set. At a tame place, if
\(\chi\) is trivial on \(H \cap \tilde K_v\), this function is the normalized spherical vector
for \(\chi\). The results below concern the choice-defined function for every \(\chi\); in
particular they apply to the normalized spherical vector.

## Results

### General cocycle data (section `General`)

- `exists_inv_mul_mem_liftedLevel_of_kpLocalSphericalVector_ne_zero`: at a tame place \(v\),
  for \(H \le \tilde H_v\), any character \(\chi\) of \(H\), \(x \in \tilde H_v\) and
  \(k \in \tilde K_v\), if `kpLocalSphericalVector D hA v H χ` does not vanish at \(xk\), then
  some \(m \in H\) has \(m^{-1} x \in \tilde K_v\).

### Exponents at a finite place

- `kpLocalExponent v : (placeCompletion K (.inl v))ˣ →* Multiplicative ℤ` is the exponent
  `unitsExponent v` (the exponent \(e\) with `Valued.v u = exp e` on `v.adicCompletion K`),
  transported along the comparison `finitePlaceCompletionRingEquiv v` of the completion
  `placeCompletion K (.inl v)` with `v.adicCompletion K`.
- `kpLocalExponent_algebraMap`: on the image of \(a \in K^\times\), `kpLocalExponent v` equals
  `unitExponent K v a`.
- `kpLocalExponent_eq_one_of_mem`: a unit \(u\) with \(u\) and \(u^{-1}\) in
  `kpNumberFieldIntegralRings (.inl v)` has trivial exponent.
- `exists_pow_eq_unitExponent_of_local`: if the image of \(a \in K^\times\) in \(K_v^\times\) is
  \(b^n w\) with \(w\) such a unit, the exponent of \(a\) at \(v\) is an \(n\)-th power, i.e.
  divisible by \(n\).
- `exists_pow_eq_unitExponent_of_torusScalarPower`: if the image of \(t \in (K^\times)^r\) in
  \((K_v^\times)^r\) is \(p w\) with \(p\) in `torusScalarPowerSubgroup c n r` and \(w\) a tuple of
  such units, then the exponents at \(v\) of \(t_i/t_j\) and of \(t_i^m\), \(m = r - 1 + 2rc\), are
  divisible by \(n\).

### Compact sets of ideles

- `exists_subset_sUnitIdeles_of_isCompact`: a compact set of ideles is contained in
  `sUnitIdeles K S` for some finite set \(S\) of finite places.

### The number field cover (namespace `WeilHilbertSymbol`)

Here \(D_0\) = `kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, under the hypothesis `hcoeff`
relating the Steinberg defects to the place pairing, and \(H\) is a family of local maximal
commutative subgroups of the covered tori (`IsKPLocalMaximalAbelianFamily D₀ H`). Let \(v\) be a
tame finite place with \(\tilde K_v \cap \tilde H_v \le H_v\), \(\chi\) a character of \(H_v\),
\(x, k \in E_v\) with \(k \in \tilde K_v\), and suppose `kpLocalSphericalVector D₀ hA v (H v) χ`
does not vanish at \(xk\) (no triviality of \(\chi\) on \(H_v \cap \tilde K_v\) is assumed).

- `exists_torusScalarPower_mul_integral_of_kpLocalSphericalVector_ne_zero`: if \(q_v(x)\) is the
  diagonal matrix of \(t \in (K_v^\times)^r\), then \(t = p w\) with \(p\) in
  `torusScalarPowerSubgroup c n r` and \(w\) a tuple of units \(w_i\) with \(w_i, w_i^{-1}\) in
  `kpNumberFieldIntegralRings (.inl v)`.
- `exists_pow_eq_unitExponent_of_kpLocalSphericalVector_ne_zero`: if \(q_v(x)\) is the diagonal
  matrix of the image of \(t \in (K^\times)^r\), then the exponents at \(v\) of \(t_i/t_j\) and of
  \(t_i^m\), \(m = r - 1 + 2rc\), are divisible by \(n\) for all \(i, j\).

## Proofs

**Support.** Suppose no \(m \in H\) has \(m^{-1} x \in \tilde K_v\). The function `kpLocalSphericalVector` vanishes
at \(xk\) unless \(xk = m u k'\) with \(m \in H\), \(u\) a lifted upper unipotent and
\(k' \in \tilde K_v\) (`kpLocalSphericalVector_eq_zero`). Given such a decomposition, put
\(y = m^{-1} x \in \tilde H_v\). Then \(y \cdot (y^{-1} u^{-1} y) = k' k^{-1} \in \tilde K_v\),
and \(y^{-1} u^{-1} y\) is again a lifted upper unipotent (`conj_mem_kpLocalLiftedUnipotent`), so
\(y \in \tilde K_v\) by `kpLocalTorus_mem_liftedLevel_of_mul`, a contradiction.

**Exponents.** `kpLocalExponent_algebraMap` compares both sides through `WithZero.exp`: the
exponent of the principal idele is the valuation of \(a\) (`exp_ideleExponent_unitEmbedding`),
and the comparison isomorphism sends the image of \(a\) in `placeCompletion K (.inl v)` to its
image in `v.adicCompletion K` (`finitePlaceCompletionRingEquiv_toCompletion`), whose valuation is
the valuation of \(a\) (`valuedAdicCompletion_eq_valuation'`). For
`kpLocalExponent_eq_one_of_mem`, membership in `kpNumberFieldIntegralRings` means valuation at
most \(1\) after the comparison (`mem_kpNumberFieldIntegralRings_iff_norm` and
`finitePlaceCompletionRingEquiv_mem_integers_iff`); since \(u u^{-1} = 1\), both valuations equal
\(1\). The two divisibility lemmas apply the homomorphism `kpLocalExponent v`: it kills \(w\), so
the exponent of \(t_i\) is that of \(p_i\). Writing \(p_j = \delta s_j^n\) with \(\delta^m\) an
\(n\)-th power, \(p_i/p_j = (s_i/s_j)^n\) and \(p_i^m = \delta^m s_i^{nm}\) are \(n\)-th powers in
\(K_v^\times\), whose exponents are multiples of \(n\).

**Compact sets.** The open subgroups `sUnitIdeles K S` (`isOpen_sUnitIdeles`) increase with
\(S\) and cover the ideles, since an idele has nonzero exponent at only finitely many places
(`ideleOrder_finite_support`). A compact set is contained in one of them
(`IsCompact.elim_directed_cover`).

**Number field cover.** Since \(x \in \tilde H_v\), the support lemma gives \(m \in H_v\) with
\(m^{-1} x \in \tilde K_v\). As \(H_v\) is commutative and contains \(\tilde K_v \cap \tilde H_v\),
\(m\) commutes with \(\tilde K_v \cap \tilde H_v\), so by
`kpLocalTameTorus_decomposition_of_commutes` \(m = z k_1\) with \(q_v(z)\) the diagonal matrix of
some \(p\) in `torusScalarPowerSubgroup c n r` and \(k_1 \in \tilde K_v \cap \tilde H_v\). Then
\(z^{-1} x = k_1 (m^{-1} x) \in \tilde K_v\), and \(q_v(z^{-1} x)\) is the diagonal matrix of
\(w = p^{-1} t\). Membership of \(q_v(z^{-1}x)\) in the tame level means that it and its inverse
have entries in the ring of integers; their diagonal entries are \(w_i\) and \(w_i^{-1}\), and
\(t = p w\). The last lemma combines this with
`exists_pow_eq_unitExponent_of_torusScalarPower`.
