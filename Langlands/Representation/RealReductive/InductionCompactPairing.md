# The compact pairing of the induced pictures at `ν` and `-ν̄`

Let `R` be a linear real reductive group of inner type with maximal compact subgroup `K`,
`P` a parabolic pair with inducing subgroup `S = Z_G(A) N = M A N` and
`ρ` its half-sum of positive roots, and write `H_s = splitCoord (inducingLevi s) ∈ 𝔞` for the
`𝔞`-component of `s ∈ S`. The modular character of `S` is `s ↦ e^{2ρ(H_s)}`
(`ParabolicPair.modularCharacter_inducingSubgroup`) and `G` is unimodular.

## Results

- `RealReductiveGroup.instIsInvInvariantMaximalCompactHaar`: the normalized Haar measure of `K` is
  invariant under inversion (the inverse of a Haar probability measure is again one, hence
  equal to it).
- `ParabolicPair.integral_compact_mul_right_of_inducing`: if `φ : G → ℝ` is continuous and
  `φ(s y) = e^{2ρ(H_s)} φ(y)` for `s ∈ S`, then `∫_K φ(k g) dk = ∫_K φ(k) dk` for every
  `g ∈ G`.
- `ParabolicPair.integral_compact_mul_left_of_inducing`: if `f : G → ℂ` is continuous and
  `f(y s) = e^{2ρ(H_{s⁻¹})} f(y)` for `s ∈ S`, then `∫_K f(g k) dk = ∫_K f(k) dk`.
- `ParabolicPair.inner_inducingRep_hermitianDual`: for unitary `σ`,
  `⟪(σ ⊗ e^{ν+ρ})(s) x, (σ ⊗ e^{-ν̄+ρ})(s) y⟫ = e^{2ρ(H_s)} ⟪x, y⟫`.
- `ParabolicPair.integral_inner_compactExtension_hermitianDual`: for unitary `σ` and
  continuous functions `ψ, χ : K → E` with the covariance `f(k m) = σ(m)⁻¹ f(k)` on `K ∩ M`,
  with extensions `F_ν^ψ = compactExtension σ ν ψ` and
  `F_{-ν̄}^χ = compactExtension σ (hermitianDualExponent ν) χ` to `G`,
  `∫_K ⟪F_ν^ψ(g⁻¹ k), χ(k)⟫ dk = ∫_K ⟪ψ(k), F_{-ν̄}^χ(g k)⟫ dk`.

In the compact picture, `k ↦ F_ν^ψ(g⁻¹ k)` represents the translate by `g` of the vector of
`ψ`, so the last identity says that the `L²(K)` pairing of the pictures at `ν` and `-ν̄`
is invariant: the translate by `g` at `ν` is adjoint to the translate by `g⁻¹` at `-ν̄`.

## Proofs

For the real right-translation identity, write `G = S K`. The functions
`y ↦ ofReal (±φ(y))` transform on the left under `S` by the modular character of `S`, so the
right-translation invariance of their lower `K`-integrals is
`CompactFactorization.lintegral_compact_mul_right_of_modular_hom`, applied with Haar measure
of `G`, which is right invariant because the modular function of `G` is trivial
(`RealReductiveGroup.modularCharacter_eq_one`). The Bochner integral of `φ` is the difference
of the lower integrals of its positive and negative parts.

For the complex left-translation identity, apply the real identity at `g⁻¹` to
`φ(y) = Re f(y⁻¹)` and to `φ(y) = Im f(y⁻¹)`, which transform on the left by
`e^{2ρ(H_s)}`; inversion invariance of the Haar measure of `K` turns `∫_K φ(k g⁻¹) dk` into
`∫_K Re f(g k) dk` (respectively the imaginary part), and the real and imaginary parts of the
integral are the integrals of the real and imaginary parts.

The inner-product identity multiplies the scalar factors: `conj e^{ν(H)+ρ(H)}` times
`e^{-conj ν(H) + ρ(H)}` is `e^{2ρ(H)}`, and `σ(m)` preserves the inner product.

For the pairing, set `f(y) = ⟪F_ν^ψ(g⁻¹ y), F_{-ν̄}^χ(y)⟫`. Both extensions are continuous
(`ParabolicPair.continuous_compactExtension`) and transform on the right under `S` by the
inducing representations at `s⁻¹` (`ParabolicPair.compactExtension_mul`), so by the
inner-product identity `f(y s) = e^{2ρ(H_{s⁻¹})} f(y)`. The complex left-translation identity
at `g` gives `∫_K f(g k) dk = ∫_K f(k) dk`; on `K` both extensions restrict to the given
functions (`ParabolicPair.compactExtension_apply_compact`), which turns the two sides into
the two sides of the pairing identity.

## Source

Wallach, *Real Reductive Groups I* (1988), Lemma 5.2.4, printed pp. 141–142: the pairing
`⟨f, g⟩ = ∫_K (f(k), g(k)) dk` identifies the dual of the induced module at `μ` with the
induced module of the dual at `-μ`; for unitary `σ` and the Hermitian inner product this is the
pairing of the exponents `ν` and `-ν̄` above. The proofs above derive the invariance from the
`K`-Jacobian identity `CompactFactorization.lintegral_compact_mul_right_of_modular_hom`.
