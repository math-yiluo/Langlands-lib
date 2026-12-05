# The classes of `GL_m(E)` in a regular elliptic class of `GL_{md}(F)`

Lean module: `Langlands.BaseChange.CyclicInductionClassCount`, namespace `Langlands.BaseChange`.
It imports `Langlands.BaseChange.CyclicInductionGaloisConjugacy`.

Throughout, `E/F` is a field extension, `σ : E ≃ₐ[F] E` with `IsCyclicAlgebra σ d` (so `E/F` is
cyclic of degree `d` with generator `σ`), `b : Module.Basis (Fin d) F E`, and
`ι = restrictionEmbedding b m : GL_m(E) → GL_{md}(F)`. The entrywise action of `τ ∈ Gal(E/F)`
on `GL_m(E)` is `entrywiseAut τ m`, written `s ↦ τ(s)` below.

For a regular elliptic `ι(s)`, the `GL_m(E)`-classes whose images are conjugate to `ι(s)` in
`GL_{md}(F)` are the `d` pairwise distinct classes of `σ^i(s)` for `0 ≤ i < d`. Henniart–Herb use
this decomposition in their global comparison in *Automorphic induction for `GL(n)` (over
local non-archimedean fields)*, Duke Math. J. 78 (1995), §7.7 (printed p. 168). Their local
class calculation in §3.10 (printed p. 144) uses Galois conjugates of the irreducible factors
of a separable minimal polynomial. The Lean proof uses characteristic polynomials through
`exists_conj_entrywiseAut_of_restriction_conj`.

## Results

* `prod_map_pow_mem_lifts`: for a polynomial `R` over `E`, the product
  `∏_{i<d} σ^i(R)` of its Galois conjugates has its coefficients in `F` (it lies in
  `Polynomial.lifts (algebraMap F E)`). The product is the product over all of `Gal(E/F)`
  (`cyclicEmbeddings`), so `σ` fixes it, and the fixed field of `σ` is `F` (the last component
  of `IsCyclicAlgebra`).
* `irreducible_charpoly_of_restrictionEmbedding`: if the characteristic polynomial of `ι(s)` is
  irreducible over `F`, the characteristic polynomial `P` of `s` is irreducible over `E`.
  Proof: over `E`, `charpoly ι(s) = ∏_{i<d} σ^i(P)` (`charpoly_restrictionEmbedding_map`), so
  `m > 0` (otherwise `charpoly ι(s) = 1`). Let `R` be a monic irreducible factor of `P`. The
  product `∏_{i<d} σ^i(R)` descends to a monic `R₀` over `F` of degree `d · deg R` that divides
  `charpoly ι(s)`. Since `charpoly ι(s)` is irreducible, `R₀` is a unit times it, so
  `d · deg R = md`, `deg R = m`, and `R = P`.
* `eq_of_charpoly_entrywiseAut_pow_eq`: if `ι(s)` is regular semisimple (its characteristic
  polynomial is separable) and `m > 0`, the characteristic polynomials of `σ^i(s)`, `0 ≤ i < d`,
  are pairwise distinct. If two of them are equal for `i ≠ j`, the square of a polynomial of
  degree `m > 0` divides the separable polynomial `∏_k charpoly σ^k(s) = charpoly ι(s)`, which
  is impossible.
* `pos_of_irreducible_charpoly`: a matrix in `GL_n(K)` with irreducible characteristic polynomial
  has `n > 0`.
* `card_filter_restrictionEmbedding_conj` (the class count). Let `r j`, `j < n`, be pairwise
  non-conjugate elements of `GL_m(E)` and `Q ∈ GL_{md}(F)` regular elliptic. Assume that every
  `s ∈ GL_m(E)` with `ι(s) y = y Q` for some `y ∈ GL_{md}(F)` is conjugate to some `r j`, and
  that some `s₀` with `ι(s₀) y₀ = y₀ Q` exists. Then exactly `d` indices `j` satisfy
  `∃ y, ι(r j) y = y Q`.

## Proof of the class count

`ι(s₀)` is conjugate to `Q`, so it has the characteristic polynomial of `Q`, which is separable
and irreducible. So `ι(s₀)` is regular semisimple, the characteristic polynomial of `s₀` is
irreducible over `E` (`irreducible_charpoly_of_restrictionEmbedding`), and `m > 0`.

For `i < d`, put `s_i = σ^i(s₀)` and `g_i = S_i y₀` with `S_i = restrictionGaloisUnit b σ^i m`.
By `restrictionEmbedding_entrywiseAut`, `ι(s_i) = S_i ι(s₀) S_i⁻¹`, so `ι(s_i) g_i = g_i Q`. By
the covering hypothesis, `s_i` is conjugate to `r (jf i)` for an index `jf i`, and then
`ι(r (jf i))` is conjugate to `Q` as well. The map `jf` is injective: conjugate matrices have the
same characteristic polynomial (`charpoly_glConj`), so `jf i = jf i'` gives
`charpoly s_i = charpoly s_{i'}`, hence `i = i'` by `eq_of_charpoly_entrywiseAut_pow_eq`.

Conversely, if `ι(r j) y = y Q`, then `ι(r j)` is conjugate to `ι(s₀)`. By
`exists_conj_entrywiseAut_of_restriction_conj`, `r j` is conjugate to `σ^e(s₀) = s_e` for some
`e < d`, hence to `r (jf e)`, and `j = jf e` because the `r j` are pairwise non-conjugate. So the
set of indices `j` with `ι(r j)` conjugate to `Q` is the image of the injective map
`jf : Fin d → Fin n`, which has `d` elements.

## Use

`Langlands.TraceFormula.GeneralLinearInductionTraceComparisonProof` applies
`card_filter_restrictionEmbedding_conj` to the rational representatives of the simple trace
formula for `GL_m` over `L`. Write `T_G(k)` for the weighted geometric term of the
`GL_{ml}(K)` representative `q_k`. If `c · T_G(k) ≠ 0`, exactly `l` representatives on the
`GL_m(L)` side map to the class of `q_k` and each contributes `c · T_G(k)`. If
`c · T_G(k) = 0`, every representative paired with `q_k` contributes zero.
