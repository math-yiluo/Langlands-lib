# Proof of the seminorm bound for the continued Jacquet integral of `GL_r(ℂ)`

`Langlands.KazhdanPatterson.kpComplexJacquetContinuationSeminormBound` proves
`KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBoundStatement`). For every `r`, weights `k` and compact set
`C` of parameters there are finitely many words `D` of skew-Hermitian matrices and a constant `M`
with the following property. Let `F` be a `U(r)`-finite flat family and `c` an entire function equal
to the Jacquet integral `kpComplexCoordinateJacquetIntegral (F s)` on the dominant region. If
`|R(D) F_0| ≤ B` on `U(r)` for all these words, then `|c s| ≤ M B` on `C`.

The statement's Markdown cites Jacquet (2009, §3.3 and §7.2) and Wallach, *Real Reductive Groups
II*, Theorem 15.4.1. The proof here takes a different route; it is assembled from the modules
listed below. The `U(r)`-finiteness hypothesis is not used.

## Rank zero

`kpComplexCoordinateJacquetIntegral_zero`: on `GL_0(ℂ)` the coordinate space is a point, so the
Jacquet integral of `f` is `f 1`. `seminormBound_zero`: every `s` is dominant, so `c s = F_s(1) =
F_0(1)` by flatness, and `S = {[]}`, `M = 1` work.

## Positive rank

`seminormBound_succ` treats `GL_{n+1}(ℂ)`. Let `R₀ ≥ 0` bound the norms of the points of `C`, and
choose an integer `m > 2R₀`. Put `Δ = shiftVec m`, `Δ_l = m(l+1)`.

1. **Shift.** By `nPic_flat_shift` (module `KPComplexJacquetFlatShift`), for every `s`,
   `nPic (F s) = P · nPic (F (s - Δ))` with the polynomial `P = shiftPoly n ^ m` in the
   coordinates of the open cell and their conjugates.
2. **Reachability.** By `reachable_of_mem_polySpace` (module `KPComplexJacquetPolynomialWeights`)
   there are a depth `L` and finitely many words `w` with entire coefficients `c_w` such that
   `jac (P · nPic G) = ∑_w c_w(s') jac (nPic (R(w) G))` for every `s'` with `IsDeep L s'` and every
   `G` in the principal series of `kpComplexCharacterFamily k s'`. Hence
   `c s = g(s) := ∑_w c_w(s - Δ) · jac (nPic (R(w) F_{s-Δ}))` whenever `s` is dominant and
   `IsDeep L (s - Δ)`.
3. **Identity theorem.** Let `V = {s : s - Δ ∈ chamber n}`, an open convex set
   (`convex_shifted_chamber`). The function `g` is holomorphic on `V` by `differentiableOn_jac_word`
   (module `KPComplexJacquetChamberTerms`) and `differentiableOn_list_sum`. The set of dominant `s`
   with `IsDeep L (s - Δ)` is open (`isOpen_isDeep`, `mem_kpComplexDominantRegion_iff_chamber`).
   It contains the point `p₀ = (T(n - i))_i` with `T = |L| + 1`, which lies in `V`. So `c = g` on
   `V` by `eqOn_of_differentiableOn_convex`. As `m > 2R₀`, `C ⊆ V`.
4. **Bound.** Let `s ∈ C`; then `‖s - Δ‖ ≤ R₀ + ‖Δ‖` and `Re(s - Δ)_l ∈ [lo l, hi l]` with
   `lo l = -R₀ - m(l+1)` and `hi l = R₀ - m(l+1)`, so `hi (l+1) < lo l`.
   - The coefficients `c_w(s - Δ)` are bounded on `C` by some `A_w`.
   - By `exists_compactWordBound_uniform` (module `KPComplexJacquetUniformWordBound`) there are
     finite sets `S_w` of skew-Hermitian words and constants `C_w` with
     `|R(w) F_{s-Δ}| ≤ C_w B` on `U(n+1)`. Here `|R(D) F_{s-Δ}| = |R(D) F_0| ≤ B` on `U(n+1)` for
     `D ∈ S_w`, by flatness and `iteratedRightDerivative_eqOn_unitary`.
   - By `norm_jac_nPic_le` (module `KPComplexJacquetSeminormEstimates`),
     `|jac (nPic (R(w) F_{s-Δ}))| ≤ C_w B I₀`, where `I₀` is the sum over the corners of the box of
     the integrals of the spherical majorants.

   With `S = ⋃_w S_w` and `M = ∑_w A_w C_w I₀`, this gives `|c s| ≤ M B`.

The theorem `kpComplexJacquetContinuationSeminormBound` combines the two cases.

## Modules of the proof

- `KPComplexJacquetWeightedPolynomials`, `KPComplexJacquetUnipotentPolynomials`: polynomial
  functions of the coordinates, weights, matrices of polynomials.
- `KPComplexJacquetKazhdanInduction`: the abstract induction on the weight.
- `KPComplexJacquetUnipotentPicture`, `KPComplexJacquetFirstOrder`: the open-cell picture and the
  first-order formula for right derivatives.
- `KPComplexJacquetMinors`, `KPComplexJacquetOpenCellBridge`, `KPComplexJacquetIntegrability`:
  integrability of polynomial weights.
- `KPComplexJacquetIntegrationByParts`, `KPComplexJacquetDivergence`, `KPComplexJacquetStep`:
  integration by parts and the first-order identity for the Jacquet functional.
- `KPComplexJacquetReachability`, `KPComplexJacquetPolynomialWeights`: every polynomial weight is
  reachable by right derivatives.
- `KPComplexJacquetUniformWordBound`, `KPComplexJacquetCompactExpansion`: word derivatives on
  `U(n+1)`.
- `KPComplexJacquetChamberTerms`: holomorphy of the word terms.
- `KPComplexJacquetFlatShift`: the Gram shift.
- `KPComplexJacquetSeminormEstimates`: the corner bound and the identity theorem.
