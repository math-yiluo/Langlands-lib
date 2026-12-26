# Block decompositions of L-parameters under a change of Weil coordinates

Let `K` be a `p`-adic field with local Weil group `W_K`, and let `α` be a topological
automorphism of `W_K` that preserves the norm character `‖·‖ = localNormCharacter K`.
For an L-parameter `φ : W_K × SL₂(ℂ) → GL_N(ℂ)`, `changeWeil α φ` is the parameter
`(w, x) ↦ φ(α w, x)`. This module shows that a decomposition of the geometric
Weil–Deligne class of `φ` into special blocks `⊕_i σ_i ⊗ Sp(m_i + 1)` gives the
decomposition `⊕_i (σ_i ∘ α) ⊗ Sp(m_i + 1)` of the geometric class of `changeWeil α φ`
(`isBlockSum_changeWeil`). The automorphism used is conjugation by a lift of the
nontrivial element of `Gal(E/F)`, for a quadratic extension `E/F`.

The geometric Weil–Deligne pair of `φ` (the Library's `localWDPair`) has the action
`w ↦ φ(w, diag(‖w‖^{1/2}, ‖w‖^{-1/2}))`. Its monodromy `deligneMonodromy φ` is read off
from the values of `φ` on `{1} × SL₂(ℂ)`.

## Contents

- `deligneMonodromy_changeWeil`: the monodromy of `changeWeil s φ` equals that of `φ`,
  since it only uses `φ` on `{1} × SL₂(ℂ)` and `s 1 = 1`.
- `WeilNorm.diagonal_eq_of_norm_eq`: the diagonal element
  `diag(‖w‖^{1/2}, ‖w‖^{-1/2})` of a Weil norm depends only on the value `‖w‖`.
- `localGeometricNorm_comp`: if `α` preserves the norm character, it preserves the
  geometric norm, because the geometric norm is the norm character read in `ℝ`
  (`localGeometricNorm_spec`).
- `localWDPairChangeWeilEquiv α hα φ` identifies the restriction along `α` of the
  geometric pair of `φ` (the construction `restrictInvariant` of
  `Langlands.WeilDeligne.InvariantRestriction`) with the geometric pair of
  `changeWeil α φ`. The underlying linear map is the identity. At `w` the two actions are
  `φ(α w, diag(α w))` and `φ(α w, diag(w))`, which agree by the two previous lemmas. The
  monodromies agree by `deligneMonodromy_changeWeil`.
- `isBlockSum_changeWeil α hα φ h`: given an equivalence `⊕_i B_i ⊗ Sp(m_i + 1) ≃ A`
  witnessing `IsBlockSum K σ m` for the geometric class of `φ`, choose an equivalence
  of `A` with the geometric pair of `φ`. Restrict both along `α`
  (`restrictInvariantEquiv`) and use `directSumBlockRestrictInvariantEquiv` and
  `localWDPairChangeWeilEquiv`. This gives `⊕_i (B_i ∘ α) ⊗ Sp(m_i + 1)` equivalent to
  the geometric pair of `changeWeil α φ`. The class of `B_i ∘ α` is the image of `σ_i`
  under `continuousIrreducibleRestrictEquiv α`, by `forget_continuousIrreducibleRestrictClass`.
- `GeometricColumn.localNormCharacter_conjugation s w`: for a quadratic Weil lift `s`
  of `E/F`, the automorphism `GeometricColumn.conjugation s` of `W_E` preserves the norm
  character of `E`. The norm character of `E` is the norm character of `F` composed with
  the inclusion `W_E → W_F` (`localNormCharacter_extensionWeilMap`). That inclusion
  carries `conjugation s w` to a conjugate `g⁻¹ (ι w) g` in `W_F`
  (`extensionWeilMap_finiteGaloisWeilConjugation`). A character with values in the
  commutative group `ℂˣ` is constant on conjugacy classes.
