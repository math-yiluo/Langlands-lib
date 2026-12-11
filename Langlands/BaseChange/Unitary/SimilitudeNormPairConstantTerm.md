# Constant terms of spherical norm pairs for unramified unitary similitudes

This module proves `unramifiedSimilitudeNormPairConstantTerm D :
UnramifiedSimilitudeNormPairConstantTerm D` for every unramified similitude datum `D` over a
characteristic-zero nonarchimedean local field `F` and every `n` with `[NeZero n]`. The
statement `UnramifiedSimilitudeNormPairConstantTerm` (module
`Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent`) says that for a standard Levi
shape `P` and a Satake norm pair `(f, φ)` (`IsNormPair`), the normalized constant terms
`f_P` of `f` along `P` and `φ_P` of `φ` along the corresponding upper shape, the latter
twisted by `D.action`, are Schwartz–Bruhat functions forming a Levi norm pair
(`IsLeviNormPair`): both are spherical for the integral points of their Levis, and
`leviSatakeTransform P f_P χ = leviSatakeTransform P_L φ_P (χ ∘ D.torusNorm)` for every
unramified character `χ`.

Source: the constant-term compatibility of Satake transforms, Haines, Equation (3.3.2) and
Corollary 3.3.2, pp. 16–17,
[Haines 2009, arXiv v3](https://arxiv.org/abs/0808.3426v3).

## Proof

The proof is a direct assembly of the helper modules in
`Langlands/BaseChange/Unitary/SimilitudeNormPairConstantTerm/`:

- `Blocks` and `Radical`: the Levi projection of the standard parabolic and the splitting
  `N = (N ∩ M) N_P` of the upper unitriangular radical;
- `Haar`: the Haar measure of `N` is the product of those of `N ∩ M` and `N_P`, and the
  Borel modulus is the product of the Levi Borel modulus and the parabolic modulus;
- `ParabolicModulus`: the parabolic modulus is trivial on the integral points of the Levi and
  on `N ∩ M`;
- `ConstantTerm`: for an endomorphism `θ` preserving `K` and a spherical `f`, the normalized
  constant term is a spherical Schwartz–Bruhat function on the Levi whose Levi Satake
  transform is the Satake transform of `f`, for every character of the torus;
- `ActionLevel`: `D.action` preserves the hyperspecial subgroup of the upper group.

Given the norm pair `(f, φ)`, the proof takes `f_P` and `φ_P` to be the normalized constant
terms, which are Schwartz–Bruhat by `normalizedConstantTerm_mem` (with `θ` the identity for
`f` and `D.action` for `φ`, using `action_mem_K`). Both are spherical by
`mem_biInvariant_of_eq_normalizedConstantTerm`. For the Satake identity it applies
`leviSatakeTransform_eq_satakeTransform` on both sides and concludes with the norm-pair
identity `satakeTransform f χ = satakeTransform φ (χ ∘ D.torusNorm)` of `(f, φ)`. The unit
with powers tending to zero is the uniformizer `uniformizerUnit F` for the base model
(`tendsto_uniformizerUnit_pow_zero`), and its image in the unramified algebra `L` for the
upper model, using the continuity of `F → L → D.upper.M` (`continuous_upperScalarHom`).
