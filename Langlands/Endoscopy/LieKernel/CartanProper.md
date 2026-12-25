# Properness of rational orbits on a regular Cartan subalgebra

This module proves `Langlands.Endoscopy.LieKernel.CartanPropernessStatement`
(`Langlands/Endoscopy/LieKernel/CartanCompactness.lean`) as the theorem
`Langlands.Endoscopy.LieKernel.CartanProper.cartanProperness`.

Let `F` be a nonarchimedean local field of characteristic zero, `G` a connected
reductive group over `F`, `x` a regular point of the Lie algebra `𝔤 = Space G` and
`𝔱 = Cartan G x` its Cartan subalgebra (the kernel of `ad x`). For every compact set
`K ⊆ 𝔤` there is a compact set `C ⊆ 𝔱` containing every `v ∈ 𝔱` such that `g • v ∈ K`
for some rational point `g` of `G`. The statement concerns all of `𝔱`, regular and
non-regular points alike, and the proof uses no regularity of `v`.

## The argument

Fix a representation `σ : G → GL_N` whose differential `dσ : 𝔤 → 𝔤𝔩_N` is
injective (`Lie.exists_injective_kernelDifferential`). Let
`φ : 𝔤 → F^N` send `v` to the coefficients of `X^0, …, X^(N-1)` in the
characteristic polynomial of `dσ(v)` (`RationalLie.tangentCoefficients`). Then:

1. `φ` is continuous (`RationalLie.continuous_tangentCoefficients`) and invariant
   under conjugation by rational points (`RationalLie.tangentCoefficients_smul`).
2. `φ` is homogeneous coordinatewise: for `a ≠ 0` the coefficient of `X^i` of
   `charpoly(a • A)` is `a^(N-i)` times that of `charpoly(A)`
   (`tangentCoefficients_smul_scalar`, from
   `BaseChange.AuxiliaryTransfer.charpoly_smul_eq_scaleRoots`). Each exponent
   `N - i` with `i < N` is positive.
3. On `𝔱`, `φ` vanishes only at `0` (`eq_zero_of_coeff`). If all lower
   coefficients of `charpoly(dσ(z))` vanish then `charpoly(dσ(z)) = X^N`, the
   characteristic polynomial of `dσ(0)`. Since `z` commutes with `x` and the
   centralizer of `x` is represented by a maximal torus, the theorem
   `CommutingPerturbation.commuting_zero` (with the algebraic closure of `F`) gives
   `z = 0`.

Choose a basis of `𝔱`, giving a linear isomorphism `e : 𝔱 ≃ F^d`, and let
`L : F^d → 𝔤` be `e⁻¹` followed by the inclusion. `L` is continuous because `𝔤`
carries its module topology. The composite `φ ∘ L : F^d → F^N` therefore satisfies
the hypotheses of the following lemma, applied with the absolute value of `F` as
a nontrivially normed field (`LocalGalois.localNormedField`, whose topology is
the given one) and the proper space `F^d`.

**Shell lemma** (`isBounded_norm_le`, `isCompact_preimage`). Let `E` be a proper
normed space over a nontrivially normed field `𝕜`, and let `h : E → 𝕜^n` be
continuous, with `h(a • w)_i = a^(n-i) h(w)_i` for `a ≠ 0`, and `h(w) = 0` only for
`w = 0`. Then every set `{w : ‖h(w)‖ ≤ B}` is bounded, so preimages of compact sets
under `h` are compact.

*Proof.* Take `c ∈ 𝕜` with `‖c‖ > 1`. The shell
`S = {w : ‖c‖⁻¹ ≤ ‖w‖ ≤ 1}` is compact and avoids `0`, so `‖h‖` has a positive lower
bound `m₀` on `S`. Let `‖h(w)‖ ≤ B` and `‖w‖ > 1`. Rescaling (`rescale_to_shell`)
gives `d ≠ 0` with `d • w ∈ S`, so `‖d‖ ‖w‖ < 1` and `‖d‖ ≤ 1`. By homogeneity
`‖h(d • w)_i‖ = ‖d‖^(n-i) ‖h(w)_i‖ ≤ ‖d‖ B`, hence `m₀ ≤ ‖d‖ B`. Multiplying by `‖w‖`
gives `m₀ ‖w‖ ≤ B`. So the set lies in the closed ball of radius `max 1 (B / m₀)`.

**Conclusion.** `φ(K)` is compact, so `Q = (φ ∘ L)⁻¹(φ(K))` is a compact subset of
`F^d`. Take `C = e⁻¹(Q)`, which is compact because `e⁻¹ : F^d → 𝔱` is continuous
into the subspace topology. If `v ∈ 𝔱` and `g • v ∈ K`, then
`φ(L(e v)) = φ(v) = φ(g • v) ∈ φ(K)` by invariance, so `e v ∈ Q` and `v ∈ C`.

## Declarations

- `isBounded_norm_le`, `isCompact_preimage`: the shell lemma above.
- `eq_zero_of_coeff`: on the Cartan subalgebra of a regular point, the lower
  characteristic coefficients of an injective differential vanish only at `0`.
- `tangentCoefficients_smul_scalar`: homogeneity of the characteristic coefficients.
- `cartanProperness : CartanPropernessStatement`.
