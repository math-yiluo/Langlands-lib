# Finiteness of power Selmer groups of a number field

Let \(K\) be a number field, \(n\) a natural number and \(S\) a finite set of finite places of
\(K\) (height-one primes of \(\mathcal O_K\)). This module proves that the elements of
\(K^\times\) whose valuation at every finite place outside \(S\) is divisible by \(n\) have finite
image in \(K^\times/K^{\times n}\) when \(n \neq 0\). This is the classical finiteness of the
\(n\)-Selmer group \(K(S, n)\) of \(K\), a consequence of the finiteness of the class group and
Dirichlet's \(S\)-unit theorem. Mathlib's `IsDedekindDomain.selmerGroup` defines the same group as
a subgroup of \(K^\times/K^{\times n}\); the Mathlib file defining it contains no finiteness result.

## Definitions

- `unitExponent K v : Kˣ →* Multiplicative ℤ` is the exponent of \(a\) at the finite place \(v\),
  defined as the exponent `ideleExponent v` of the principal idele of \(a\).
  `unitExponent_eq_one_iff`: the exponent is trivial exactly when `v.valuation K a = 1`.
- `powerSelmer K n S : Subgroup Kˣ` is the subgroup of \(a \in K^\times\) whose exponent at every
  finite place \(v \notin S\) is an \(n\)-th power in `Multiplicative ℤ`, that is, divisible by
  \(n\) (`mem_powerSelmer_iff`). It is the preimage in \(K^\times\) of the Selmer group
  \(K(S, n)\).

## Results

- `mem_sUnits_iff_unitExponent`: \(a\) is an \(S\)-unit (`sUnits K S`) exactly when its exponent
  vanishes at every finite place outside \(S\).
- `finite_setOf_unitExponent_ne_one`: an element of \(K^\times\) has nonzero exponent at only
  finitely many finite places (Mathlib's `IsDedekindDomain.HeightOneSpectrum.Support.finite`
  applied to \(a\) and \(a^{-1}\)).
- `exists_sUnit_mul_pow_of_mem_powerSelmer`: if \(S \subseteq S'\) and \(S'\) has global
  uniformizers (`HasGlobalUniformizers K S'`: every finite \(v \notin S'\) has some
  \(\pi_v \in K^\times\) of exponent \(-1\) at \(v\) and \(0\) at the other finite places outside
  \(S'\)), then every \(a\) in `powerSelmer K n S` is \(u\, b^n\) with \(u\) an \(S'\)-unit. Proof:
  write the exponent of \(a\) at \(v \notin S'\) as \(n\, y_v\); with \(T\) the finite set of
  places outside \(S'\) where \(a\) has nonzero exponent, put \(b = \prod_{v \in T} \pi_v^{y_v}\).
  Then \(a\, b^n\) has exponent zero at every finite place outside \(S'\), so \(a = (a b^n)\,(b^{-1})^n\).
- `finite_map_powerSelmer` (for \(n \neq 0\)): the image of `powerSelmer K n S` in
  `Kˣ ⧸ (powMonoidHom n).range` is finite. Proof: choose \(S' \supseteq S\) with global
  uniformizers (`exists_hasGlobalUniformizers`). By the previous result the image lies in the
  image \(\varphi(U_{S'})\) of the \(S'\)-units. The kernel of \(\varphi\) contains \(U_{S'}^n\),
  and \(U_{S'}^n\) has finite index in \(U_{S'}\) by `index_pow_range`
  (\([G : G^n] = n^{\mathrm{rank}\, G} \cdot |G[n]|\) for a finitely generated commutative group
  \(G\)). Here \(U_{S'}[n]\) is finite because it injects into the \(n\)-th roots of unity of \(K\).
  So \(\varphi(U_{S'}) \cong U_{S'}/\ker\varphi\) is finite.
