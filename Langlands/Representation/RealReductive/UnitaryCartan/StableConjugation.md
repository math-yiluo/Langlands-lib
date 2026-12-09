# Stable conjugation of centralizers of regular points

Module `Langlands.Representation.RealReductive.UnitaryCartan.StableConjugation`.

Let `G = productUnitaryGroup ι n p` be the unitary group of the signature adjoint
`σ = productUnitaryInvolution ι n p` on `A = ProductMatrices ι n = ι → M_n(ℂ)` (module
`Langlands.Representation.RealReductive.UnitaryCartan`), so that `g ∈ G` exactly when
`g σ(g) = 1`. Two points of `G` are *stably conjugate* (`IsStablyConjugate`) when they are
conjugate in the unit group `Aˣ = ∏_i GL_n(ℂ)`. A point is *regular* (`IsRegularPoint`) when each
factor has `n` distinct eigenvalues.

This module proves, directly for these unitary groups, a standard fact about stable conjugacy of
regular semisimple elements: if `δ = a γ a⁻¹` with `γ, δ ∈ G`
regular and `a ∈ Aˣ`, then conjugation by `a` maps the centralizer of `γ` in `G` isomorphically
onto the centralizer of `δ` in `G`, and maps their Lie algebras onto each other. The point is
that `σ(a) a` commutes with every matrix commuting with `γ`.

## Involutions

For a real algebra `A` with an algebra involution `σ` (`Langlands.Shimura.AlgebraInvolution`):

- `units_eq_inv_of_mem_unitary`: a unitary unit `v` has `σ(v) = v⁻¹`.
- `conj_mem_unitary_iff`: for a unitary `v` and a unit `a`, the conjugate `a v a⁻¹` is unitary
  if and only if `σ(a) a` commutes with `v`. Proof: since `σ(v) = v⁻¹`,
  `(a v a⁻¹) σ(a v a⁻¹) = a (v b⁻¹ v⁻¹ b) a⁻¹` with `b = σ(a) a`, and this is `1` exactly when
  `b` commutes with `v`.
- `conj_skew_iff`: for `X` with `σ(X) = -X` and a unit `a`, the conjugate `a X a⁻¹` again
  satisfies `σ(·) = -(·)` if and only if `σ(a) a` commutes with `X`. The computation is the same:
  `σ(a X a⁻¹) = σ(a)⁻¹ (-X) σ(a)`, and this equals `-(a X a⁻¹)` exactly when `b X = X b`.

## Unitary groups

From now on `A = ι → M_n(ℂ)` and `σ = productUnitaryInvolution ι n p`.

- `commute_of_conj_mem`: if `γ ∈ G` is regular and `a γ a⁻¹ ∈ G`, then `σ(a) a` commutes with
  every matrix `X` that commutes with `γ`. By `conj_mem_unitary_iff`, `σ(a) a` commutes with
  `γ`, and a matrix commuting with a regular `γ` commutes with everything that commutes with `γ`
  (`commute_of_isRegularPoint`, module `UnitaryCartan.LieStructure`).
- `conj_mem_of_commute`: under the same hypothesis, `a w a⁻¹ ∈ G` for every `w ∈ G` commuting
  with `γ`.
- `conj_mem_unitaryLie_of_commute`: under the same hypothesis, `a X a⁻¹` lies in the Lie algebra
  `unitaryLie ι n p` for every `X` in it that commutes with `γ`.
- `commute_val_of_conj_eq`: a unit `b` with `b u b⁻¹ = u` commutes with `u` as a matrix.
- `conj_eq_of_isRegularPoint`: if `u ∈ G` is regular and the units `b` and `γ` of `A` both commute
  with `u` as matrices, then `b γ b⁻¹ = γ`.
- `pointCentralizer_eq_of_mem`: a regular point `u` commuting with a regular point `γ` has the
  same centralizer in `G` as `γ`: `pointCentralizer ι n p u = pointCentralizer ι n p γ`.
- `centralizerLie_eq_of_mem`: in the same situation, the centralizer Lie algebras
  `{X | σ(X) = -X, X u = u X}` and `{X | σ(X) = -X, X γ = γ X}` agree:
  `centralizerLie ι n p (unitaryMatrices ι n p u) = centralizerLie ι n p (unitaryMatrices ι n p γ)`.
- `conjCentralizerHom hγ a hδ` (for regular `γ` and `hδ : (δ : Aˣ) = a γ a⁻¹`): the group homomorphism
  `u ↦ a u a⁻¹` from `pointCentralizer ι n p γ` to `pointCentralizer ι n p δ`, with
  `conjCentralizerHom_apply`, and `continuous_conjCentralizerHom`.
- `conjCentralizerEquiv` (for `γ` and `δ` both regular): the same map as an isomorphism of
  topological groups `pointCentralizer ι n p γ ≃ₜ* pointCentralizer ι n p δ`; the inverse is
  conjugation by `a⁻¹`, which is allowed because `γ = a⁻¹ δ a` and `δ` is regular. Its
  application lemma is `conjCentralizerEquiv_apply`.
- `isConj_conj_of_isConj` (simultaneous conjugacy): let `x ∈ G` be regular and let `y ∈ G`
  commute with `x`. If `x₁ = a x a⁻¹` and `x₂ = b x b⁻¹` are points of `G` conjugate in `G`, then
  the points `y₁ = a y a⁻¹` and `y₂ = b y b⁻¹` of `G` are conjugate in `G`. Proof: if
  `g x₁ g⁻¹ = x₂` with `g ∈ G`, then `c = b⁻¹ g a` commutes with `x`, so it commutes with `y`
  (`x` regular), and `g y₁ g⁻¹ = b c y c⁻¹ b⁻¹ = y₂`.
