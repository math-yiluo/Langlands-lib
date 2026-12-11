# Dolbeault cochains as `K`-intertwiners

The module `Langlands.Representation.RealReductive.DolbeaultCochainIntertwiners` identifies
the Dolbeault cochain spaces `C^q(V; E)` of `Langlands.Archimedean.HermitianGrading.dolbeaultCochains`
with spaces of `K`-intertwiners, in the setting of a Harish-Chandra pair `(K, 𝔤)` with a
Hermitian grading `𝔤 = 𝔨 ⊕ 𝔭⁺ ⊕ 𝔭⁻`, a `(𝔤, K)`-module `V` (actions `π` of `𝔤`, `ρ` of `K`)
and a representation `E` of `K` with a compatible action `σ` of `𝔨` (`σ_K` of `K`). All
declarations are in the namespace `Langlands.Archimedean.HermitianGrading`.

## Declarations

- `cochainEquiv q`: the linear isomorphism between alternating `q`-linear maps
  `(𝔭⁻)^q → Hom(E, V)` and linear maps `Λ^q 𝔭⁻ ⊗ E → V`, composed from Mathlib's
  `exteriorPower.alternatingMapLinearEquiv` and `TensorProduct.lift.equiv`;
  `cochainEquiv_apply` evaluates it on `Y₁ ∧ … ∧ Y_q ⊗ e` as `c(Y)(e)`.
- `indexIntertwiners ρ σK q`: the subspace of linear maps `f : Λ^q 𝔭⁻ ⊗ E → V` with
  `f ∘ τ_q(k) = ρ(k) ∘ f` for all `k ∈ K`, where `τ_q = indexRep σK q` is the representation
  `Λ^q Ad|_{𝔭⁻} ⊗ σ_K` of the module `IndexRepresentation`; `mem_indexIntertwiners_iff`
  unfolds membership.
- `cochainEquiv_mem_indexIntertwiners_iff`: `cochainEquiv q c` is a `K`-intertwiner exactly
  when `c` satisfies the `K`-condition of the Dolbeault cochains,
  `c(Ad(k) Y₁, …, Ad(k) Y_q)(σ_K(k) e) = ρ(k) c(Y)(e)`.
- `hasDerivAt_minusAd`: if `P` is compatible (`HarishChandraPair.IsCompatible`) and `γ` is a
  tangent curve with tangent vector `X ∈ 𝔨`, then for `Y ∈ 𝔭⁻` and every linear form `μ` on
  `𝔭⁻`, `t ↦ μ(Ad(γ(t)) Y)` has derivative `μ([X, Y])` at `0`.
- `kCondition_of_kEquivariant`: for compatible `P`, finite-dimensional `𝔤` and `E`, and actions
  whose derivatives along tangent curves are given by `π` and `σ` (the hypotheses `hρ`, `hσ`,
  stated coefficientwise), every `c` satisfying the `K`-condition satisfies the `𝔨`-condition
  `π(X) c(Y)(e) = ∑_j c(Y₁, …, [X, Y_j], …, Y_q)(e) + c(Y)(σ(X) e)` for `X ∈ 𝔨`.
- `mem_dolbeaultCochains_iff_cochainEquiv_mem_indexIntertwiners`, `dolbeaultCochainsEquiv`, `finrank_dolbeaultCochains`: under
  the same hypotheses, `c ∈ C^q(V; E)` exactly when `cochainEquiv q c` is a `K`-intertwiner, so
  `C^q(V; E) ≃ Hom_K(Λ^q 𝔭⁻ ⊗ E, V)` and the two spaces have the same dimension.

## Proof of the `𝔨`-condition

Fix `c`, `Y`, `e` and a linear form `ℓ` on `V`. Both sides of the `𝔨`-condition are linear in
`X`, and `𝔨` is spanned by tangent vectors of curves in `K`
(`HarishChandraPair.IsCompatible.kAlgebra_le_span_tangent`, with the reverse inclusion
`span_tangent`), so it suffices to treat a tangent vector `X` of a curve `γ` with `γ(0) = 1`
(the induction is `Submodule.span_induction`). Expanding `e` in a basis `(e_m)` of `E`,

`ℓ(c(Y')(e')) = ∑_m e_m^*(e') · Φ_m(Y')`, with `Φ_m(Y') = ℓ(c(Y')(e_m))` multilinear.

By the `K`-condition, `ℓ(ρ(γ(t)) c(Y)(e)) = ∑_m e_m^*(σ_K(γ(t)) e) · Φ_m(Ad(γ(t)) Y)`. The left
side has derivative `ℓ(π(X) c(Y)(e))` at `0` by `hρ`; the right side has derivative
`∑_m (e_m^*(σ(X) e) Φ_m(Y) + e_m^*(e) ∑_j Φ_m(Y₁, …, [X, Y_j], …, Y_q))` by `hσ`, the product
rule and the derivative of a multilinear map along curves with differentiable coefficients
(`Langlands.Archimedean.hasDerivAt_multilinear_of_weak`, with `hasDerivAt_minusAd`). Equating
the derivatives (`HasDerivAt.unique`) and collecting the sums gives the `𝔨`-condition after
applying `ℓ`; since linear forms separate points (`Module.forall_dual_apply_eq_zero_iff`), the
condition holds.

## Sources

The cochain spaces are those of the relative complex described in `DolbeaultComplex.md`
(after Knapp and Vogan). Their identification with `K`-intertwiners, and the proof above that
the `𝔨`-condition follows from the `K`-condition by differentiation, follow no printed source.
