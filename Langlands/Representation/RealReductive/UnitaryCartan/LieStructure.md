# Lie structure of `∏_i U(p_i, n - p_i)` and of its regular centralizers

Module `Langlands.Representation.RealReductive.UnitaryCartan.LieStructure`.

Let `G = productUnitaryGroup ι n p` be the unitary subgroup `{g | g σ_p(g) = 1}` of
`(ι → M_n(ℂ))ˣ` for the signature adjoint `σ_p = productUnitaryInvolution ι n p` (module
`Langlands.Representation.RealReductive.UnitaryCartan`); equivalently, `G` is the set of units
fixed by `g ↦ σ_p(g⁻¹)`. Factorwise, `σ_p(X)_i = J_i X_i^* J_i` with
`J_i = diag(1^{r_i}, (-1)^{n-r_i})` and `r_i = min(p_i, n)`: the `k`-th diagonal entry is `1`
exactly when `k < p_i`. So `G` is the product over `i ∈ ι` of the unitary groups of the hermitian
forms `J_i`, that is, of `U(p_i, n - p_i)` when `p_i ≤ n`, and of the compact group `U(n)` when
`p_i ≥ n`. Throughout, `U(p_i, n - p_i)` denotes the unitary group of `J_i`. This module gives `G` the structure of a
linear Lie group in the sense of `Langlands.LinearLieGroup.IsExpLieAlgebra`. It shows that `G` is
unimodular. For a regular point `γ`, it shows that the centralizer of `γ` is a commutative closed
subgroup whose Lie algebra is abelian and fixed by the adjoint action. These are standard
facts about the centralizers of regular semisimple elements in unitary groups. They are the
inputs needed to apply a Weyl integration formula to `G` and to the centralizer `H` of a regular
point, in which the Haar measure is weighted by the absolute value `|det(1 - Ad(u⁻¹))|` of the
determinant of the map induced by `1 - Ad(u⁻¹)` on `𝔤/𝔥`, the quotient differential of the
conjugation map (Wallach, *Real Reductive Groups I*, 1988, §2.4.4).

## Normed algebra structure

`ProductMatrices ι n = ι → M_n(ℂ)` has no global norm. The module installs a local one:

- `productMatrices_isModuleTopology`: the product topology on `ι → M_n(ℂ)` is its topology as a
  finite-dimensional real vector space (`isModuleTopologyOfFiniteDimensional`).
- `productMatricesNormedRing`, `productMatricesNormedAlgebra`: the normed ring and normed real
  algebra structures `moduleNormedRing`, `moduleNormedAlgebra`. Their norm is the operator norm
  of left multiplication, and they induce the product topology. They are definitions, installed
  with `attribute [local instance]`. `productMatrices_completeSpace` gives completeness.

All the statements below use this norm. The group `G`, its topology and its measurable structure
are the ones of `Langlands.Representation.RealReductive.UnitaryCartan` and do not depend on the
norm.

## The Lie algebra

- `unitaryLie ι n p` is the kernel of `id + σ_p` on `ι → M_n(ℂ)`. `mem_unitaryLie_iff`:
  `X ∈ unitaryLie ι n p ↔ σ_p(X) = -X`.
- `involution_exp`: `σ_p(exp X) = exp(σ_p X)`. `exp_mul_exp_neg`: `exp X · exp(-X) = 1`.
- `isExpLieAlgebra_unitaryLie ι n p : IsExpLieAlgebra (productUnitaryGroup ι n p) (unitaryLie ι n p)`.

  Proof: if `σ_p X = -X` then `exp X · σ_p(exp X) = exp X · exp(-X) = 1`, so `exp X ∈ G`. For the
  local converse, let `S` be the source of the local exponential chart `expPartialHomeomorph`
  and take `U = S ∩ σ_p⁻¹(S) ∩ (-S)`, an open set containing `0`. If `X ∈ U` and `exp X ∈ G`,
  then `exp(σ_p X) = σ_p(exp X) = (exp X)⁻¹ = exp(-X)`. Both `σ_p X` and `-X` lie in `S`, and
  `exp` is injective on `S`, so `σ_p X = -X`.

## The trace form and unimodularity

- `productTraceForm ι n`: the real bilinear form `B(X, Y) = ∑_i Re tr(X_i Y_i)`, with
  `productTraceForm_apply`. `unitaryTraceForm ι n p`: its restriction to `unitaryLie ι n p`.
- `conjTranspose_mem_unitaryLie`: the factorwise conjugate transpose `X ↦ (X_i^*)_i` maps the Lie
  algebra into itself. The proof compares entries, using `signatureAdjoint_entry`: the
  `(a, b)` entry of `J X^* J` is `± conj(X_{b a})`, with the sign `+` when `a` and `b` lie on
  the same side of `p_i`.
- `re_trace_mul_conjTranspose_self`: `Re tr(A A^*) ≥ 0`, with equality only for `A = 0`.
  `eq_zero_of_productTraceForm_conjTranspose`: `B(X, X^*) = 0` implies `X = 0`.
- `unitaryTraceForm_nondegenerate`: `B` is nondegenerate on `unitaryLie ι n p`. If `B(X, ·)` or
  `B(·, X)` vanishes on the Lie algebra, test it against `X^*`, which lies in the Lie algebra.
- `productTraceForm_conj`: `B(g X g⁻¹, g Y g⁻¹) = B(X, Y)` for every unit `g`, by
  factorwise cyclicity of the trace.
- `isMulRightInvariant_of_isHaarMeasure`: every Haar measure `μ` on `G` is right invariant. The
  adjoint action of `G` preserves the nondegenerate form `unitaryTraceForm`, so the Library
  theorem `IsExpLieAlgebra.isMulRightInvariant_of_adjointPreserves` (module
  `Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar`) applies.

## Topology of the group and of centralizers

- Instances `productUnitaryGroup_locallyCompactSpace` and
  `productUnitaryGroup_secondCountableTopology`: `G` is locally compact and second countable.
  These come from `IsExpLieAlgebra.locallyCompactSpace` and `secondCountableTopology_subgroup`.
- `mem_pointCentralizer_iff_commute`: `x ∈ pointCentralizer ι n p δ` (the subgroup
  `{x | x⁻¹ δ x = δ}`) exactly when the matrices of `x` and of `δ` commute.
- `isClosed_pointCentralizer`: the centralizer of every point is closed in `G`, being the set
  where the continuous map `x ↦ x⁻¹ δ x` equals `δ`. Instance
  `pointCentralizer_locallyCompactSpace`: it is therefore locally compact.

## Commutants of regular matrices

- `exists_smul_of_commute_of_nodup`: let the characteristic polynomial of `M ∈ M_n(ℂ)` have
  distinct roots, let `v` be a family of eigenvectors of `M`, one for each root, spanning `ℂⁿ`,
  and let `a` be an endomorphism commuting with `M`. Then `a` maps each `v_μ` to a multiple of
  itself. `a v_μ` is an eigenvector for `μ` or zero. Expand it in the basis `v` and compare the
  coefficients of `M (a v_μ) = μ (a v_μ)`. Since the eigenvalues are distinct, only the
  coefficient of `v_μ` survives.
- `commute_of_commute_of_nodup`: if `M.charpoly.roots` has no repeated root, any two matrices
  `A`, `B` commuting with `M` commute with each other. Choose one eigenvector for each root.
  There are `n` distinct roots, because `ℂ` is algebraically closed and the characteristic
  polynomial has degree `n`. Eigenvectors for distinct eigenvalues are linearly independent
  (`Module.End.eigenvectors_linearIndependent'`), so these form a basis. `A` and `B` are
  diagonal in it by the previous lemma, hence commute.

## Centralizers of regular points

`IsRegularPoint ι n p γ` says that every factor `γ_i` has `n` distinct eigenvalues. Write `δ` for
the matrices of `γ`.

- `commute_of_isRegularPoint`: at a regular point, any two elements of `ι → M_n(ℂ)` commuting
  with `δ` commute with each other (factorwise `commute_of_commute_of_nodup`).
- `unitaryCentralizerLie ι n p δ`: the preimage in `unitaryLie ι n p` of the Library subspace
  `centralizerLie ι n p δ = {X | σ_p X = -X, X δ = δ X}`. `mem_unitaryCentralizerLie_iff`:
  `Y` lies in it exactly when `Y` commutes with `δ`.
- `expG_mem_pointCentralizer` (any `γ`): if `Y ∈ unitaryCentralizerLie ι n p δ` then
  `exp Y` lies in the centralizer of `γ`, since `exp Y` commutes with `δ`.
- `exists_nhds_pointCentralizer` (any `γ`): for every `ε > 0` there is a neighbourhood `N` of `1`
  in `G` such that every `a` in the centralizer of `γ` lying in `N` is `exp Y` for some
  `Y ∈ unitaryCentralizerLie ι n p δ` with `‖Y‖ < ε`.

  Proof: let `V` be the set of `X` in the neighbourhood `nhd` of the exponential Lie algebra,
  with `‖X‖ < ε`, such that `δ⁻¹ X δ` lies in the source of the local exponential chart. Then
  `V` is open and contains `0`. Take `N` to be the set of `a ∈ G` whose matrix lies in `exp(V)`,
  which is open because the chart is open. Let `a = exp X` lie in the centralizer, with
  `X ∈ V`. Then `X ∈ unitaryLie` by `IsExpLieAlgebra.mem_of_mem_nhd`, and
  `exp(δ⁻¹ X δ) = δ⁻¹ a δ = a = exp X`. Both arguments lie in the source of the chart, where
  `exp` is injective, so `δ⁻¹ X δ = X`, that is, `X` commutes with `δ`.
- `pointCentralizer_mul_comm` (regular `γ`): the centralizer of `γ` is commutative.
- `unitaryCentralizerLie_commute` (regular `γ`): any two vectors of
  `unitaryCentralizerLie ι n p δ` commute in `ι → M_n(ℂ)`.
- `adjoint_eq_of_mem_pointCentralizer` (regular `γ`): `Ad(a) Y = a Y a⁻¹ = Y` for every `a` in
  the centralizer of `γ` and every `Y ∈ unitaryCentralizerLie ι n p δ`, because `a` and `Y` both
  commute with `δ` and hence with each other.
