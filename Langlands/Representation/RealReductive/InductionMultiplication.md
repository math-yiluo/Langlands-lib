# Multiplication of the compact picture by continuous functions on `K`

Let `P` be a parabolic pair of a linear real reductive group `G` with maximal compact subgroup
`K = R.maximalCompact`, let `σ` be a Hilbert representation of `M = P.zeroLeviSubgroup` and let
`ν, ν' ∈ P.ComplexDual`. In the compact picture every normalized induced representation
`P.normalizedInductionRep σ ν` acts on the same closed subspace of `L²(K, σ.Space)`: the classes
of the functions covariant on the right under `K ∩ M` (`P.normalizedInductionCompact σ`). This
module multiplies vectors of this subspace by continuous functions `h` on `K` that are right
invariant under `K ∩ M`, and computes how the multiplication operators intertwine the induced
representations with exponents `ν'` and `ν`.

The main result, `ParabolicPair.normalizedInductionRep_inductionMul`, is the identity behind the
shift map in the proof of Proposition 5.5.5 of Wallach, *Real Reductive Groups I* (1988), printed
p. 155, `T(f ⊗ v)(g) = f(g) y(g v)`. If `f` is a continuous function on `G` with
`f(x s) = e^{μ(H(s))} f(x)` for `s ∈ Z_G(A) N`, then multiplying by `f` maps the induced picture
with exponent `ν + μ` to the one with exponent `ν`. In the compact picture this becomes
multiplication by `f|_K`, and the action of `g ∈ G` replaces `f` by its left translate
`f(g⁻¹ ·)`.

## Results

- `tendsto_slope_bilinear`: the product rule for difference quotients at `0` under a bounded
  bilinear map `B`: if the difference quotients of `a` and `b` tend to `a'` and `b'`, those of
  `t ↦ B(a t, b t)` tend to `B a' b₀ + B a₀ b'`.

### Multiplication operators on `L²(K, σ.Space)`

- `ParabolicPair.compactMul σ`: the bounded bilinear map `C(K) × L²(K, σ.Space) → L²(K, σ.Space)`,
  `(h, f) ↦ h f`, given by Hölder's inequality for the exponents `(∞, 2, 2)`; the operator norm of
  multiplication by `h` is at most the sup norm of `h`. `coeFn_compactMul` says that `h f` is
  represented by `k ↦ h(k) f(k)`, `compactMul_toLp` treats continuous `f`, and `compactMul_compactMul`
  and `compactMul_one` say that it is an action of the algebra `C(K)`.
- `ParabolicPair.IsCompactInvariant h`: `h(k m) = h(k)` for `m ∈ K ∩ M`;
  `ParabolicPair.compactInvariant` is the submodule of `C(K)` of such functions.
- `ParabolicPair.isCompactCovariant_smul` and
  `ParabolicPair.compactMul_mem_normalizedInductionCompact`: multiplication by an invariant `h`
  preserves covariant functions and the compact picture.
- `ParabolicPair.inductionMul σ ν ν'`: multiplication by an invariant `h`, as a bounded operator
  from the space of the induced representation with exponent `ν'` to the one with exponent `ν`,
  linear in `h`. `ParabolicPair.inductionMul_compactPictureVector` says that on the vector of a
  continuous covariant `ψ` (`ParabolicPair.compactPictureVector`, module
  `InductionContinuousVectors`) it is the vector of `h ψ`.

### Density of the continuous vectors

- `ParabolicPair.normalizedInductionEmbed_eq_compactPictureVector`: a smooth vector of the induced
  picture is the vector of its restriction to `K`.
- `ParabolicPair.ext_compactPictureVector`: two continuous maps on the space of the induced
  representation, with values in a Hausdorff space, that agree on the vectors of continuous
  covariant functions are equal. The smooth vectors are dense
  (`ParabolicPair.denseRange_normalizedInductionEmbed`), and each is such a vector.

### Intertwining with `K`

- `ParabolicPair.compactLeftTranslate k₀ h`: the function `k ↦ h(k₀⁻¹ k)`; it is again invariant
  (`ParabolicPair.compactLeftTranslate_mem_compactInvariant`).
- `ParabolicPair.normalizedInductionRep_compact_inductionMul`: for `k₀ ∈ K`,
  `π_ν(k₀)(h F) = h(k₀⁻¹ ·) · π_ν'(k₀) F`. Both sides are continuous in `F`, so it suffices to
  check it on continuous vectors, where `K` acts by left translation.

### Intertwining with `G`

- `ParabolicPair.IsRightCovariant μ f`: `f(x s) = e^{μ(H(s))} f(x)` for `s ∈ Z_G(A) N`, where
  `H(s) ∈ 𝔞` is the `𝔞`-coordinate of the `Z_G(A)`-component of `s`. It is preserved by left
  translation (`ParabolicPair.IsRightCovariant.translate`).
- `ParabolicPair.compactRestrict hf`: the restriction to `K` of a continuous `f` on `G`. If `f` is
  right covariant, its restriction is invariant under `K ∩ M`
  (`ParabolicPair.compactRestrict_mem_compactInvariant`), since `H(m) = 0` for `m ∈ M`
  (`ParabolicPair.splitCoord_inducingLevi_of_mem`).
- `ParabolicPair.inducingRep_add`: `(σ ⊗ e^{ν + μ + ρ})(s) = e^{μ(H(s))} (σ ⊗ e^{ν + ρ})(s)`.
- `ParabolicPair.compactExtension_smul`: for right covariant `f` with exponent `μ`, the extension
  to `G` with exponent `ν` of `k ↦ f(k) ψ(k)` is `f` times the extension of `ψ` with exponent
  `ν + μ`; the proof writes `x = k s` with `k ∈ K`, `s ∈ Z_G(A) N`
  (`compactPart_mul_inducingPart`).
- `ParabolicPair.normalizedInductionRep_inductionMul`: for right covariant `f` with exponent `μ`,
  `g ∈ G`, `h₁ = f|_K` and `h₂ = f(g⁻¹ ·)|_K`,
  `π_ν(g)(h₁ F) = h₂ · π_{ν+μ}(g) F` for all `F`. On continuous vectors, `G` acts by
  `ψ ↦ (k ↦ F₀(g⁻¹ k))` with `F₀` the extension of `ψ`
  (`ParabolicPair.normalizedInductionRep_compactPictureVector`), and `compactExtension_smul`
  gives the identity there; `ext_compactPictureVector` extends it to all `F`.
