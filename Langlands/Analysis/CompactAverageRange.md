# Averages over a compact group: orbit-finite vectors and dense invariant images

Module: `Langlands.Analysis.CompactAverageRange`.

Setting (as in `Langlands.Analysis.CompactGroupAverage`). `K` is a compact group with its Borel
σ-algebra and a left-invariant Borel probability measure `μ`. `V` is a complete Hausdorff
locally convex complex vector space. `σ : K →* (V →L[ℂ] V)` is a representation that is jointly
continuous on `K × V`. `compactAverage μ σ c w = ∫ c(k) σ(k) w dμ(k)` is the average of `w`
against a continuous weight `c : K → ℂ`. A vector is orbit-finite (`IsOrbitFinite σ v`) if its
orbit spans a finite-dimensional space.

## Main results

- `exists_sum_compactAverage_matrixCoeff`: an orbit-finite vector `v` is a finite sum
  `v = ∑ᵢ compactAverage μ σ (matrixCoeffWeight τ hτ i a) (b i)`, i.e.
  `v = ∑ᵢ ∫ (τ(k⁻¹) a)ᵢ σ(k) bᵢ dk`. Here `τ` is a continuous matrix representation of `K`,
  `a ∈ ℂᵈ` and `b i ∈ V`. This is the decomposition behind
  `exists_sum_compactAverage_of_isOrbitFinite` in `CompactGroupAverage`, stated here without an
  admissibility hypothesis on `σ`.
- `mem_range_of_isOrbitFinite` (orbit-finite vectors in a dense admissible image). Let
  `ι : W →ₗ[ℂ] V` be injective with dense range and intertwine a representation `ρ` of `K`
  on `W`: `σ(k) ι = ι ρ(k)`. Suppose every vector of `W` is `K`-finite, and for every
  continuous matrix representation `τ` the space `gkIntertwiners ρ d τ` is finite-dimensional
  (the admissibility condition of `IsAdmissibleGKModule`). Then every orbit-finite vector of `V`
  lies in the range of `ι`.
- `mem_closure_compactAverage_isLeftFinite` (approximation by averages against left-finite
  weights; needs `μ` positive on open sets). Suppose the left-finite continuous functions
  (`IsLeftFinite`: the left translates span a finite-dimensional space) separate the points of
  `K`. Then every `w ∈ V` lies in the closure of
  `{compactAverage μ σ c w | c left-finite}`.

## Proofs

- `exists_sum_compactAverage_matrixCoeff`. Let `τ` be the matrix of the restriction of `σ` to
  the finite-dimensional span `F` of the orbit of `v`, in a basis `b` of `F`, and let `a` be the
  coordinates of `v`. For `k ∈ K`, `v = σ(k)σ(k⁻¹)v = ∑ᵢ (τ(k⁻¹) a)ᵢ σ(k) bᵢ`. Averaging this
  identity over `k` (`μ` is a probability measure) gives the formula. Continuity of `τ` comes
  from the continuity of the orbit maps in the finite-dimensional space `F`.
- `mem_range_of_isOrbitFinite`. Write `x` as in the previous result. Fix one index `i` and
  `a`. The map `w ↦ ∫ (τ(k⁻¹) a)ᵢ σ(k) w dk` is continuous. On `ι(W)` it takes values in
  `ι(E)`, where `E = {T a : T ∈ gkIntertwiners ρ d τ}` is finite-dimensional by
  admissibility: for `w ∈ W`, the vector-valued average is computed inside the
  finite-dimensional span of the orbit of `w` and defines an intertwiner from `τ` into `ρ`.
  The subspace `ι(E)` is finite-dimensional, hence closed. Since `ι(W)` is dense, the average
  maps all of `V` into `ι(E)`, so each summand of `x`, and therefore `x`, lies in the range of
  `ι`.
- `mem_closure_compactAverage_isLeftFinite`. Given a continuous seminorm `p` and `ε`, choose a
  continuous weight `φ` (an approximate identity) with `p(compactAverage μ σ φ w - w) < ε/2`
  (`exists_seminorm_compactAverage_sub_lt`). The left-finite functions form a star subalgebra of
  `C(K, ℂ)` that contains the constants. By hypothesis they separate points, so by
  Stone–Weierstrass there is a left-finite `c` uniformly within `δ` of `φ`
  (`exists_isLeftFinite_dist_lt`). With `M` a bound for `p(σ(k) w) + p(i σ(k) w)` on the
  compact group, `p(compactAverage μ σ (c - φ) w) ≤ δ M`, and `δ` is chosen with `δ M < ε/2`.
