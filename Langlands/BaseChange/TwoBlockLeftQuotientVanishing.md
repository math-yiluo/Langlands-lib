# Vanishing of integrals over a two-block centralizer quotient

The module `Langlands.BaseChange.TwoBlockLeftQuotientVanishing` proves
`integral_leftQuotient_eq_zero_of_integrable_twoBlock`. It is the analogue, for an arbitrary
integrable function on the centralizer quotient, of the orbital statement proved in the Library
module `Langlands.BaseChange.TwoBlockConstantTermOrbitalVanishing`.

## Statement

Let `F` be a Hausdorff topological field, and let `G = GL_n(F)` be locally compact, second
countable and Hausdorff, with its Borel σ-algebra. Let `K` be a compact open subgroup of `G`.
Let `B` be a block shape of `n` with exactly two blocks, and let `m` be a point of the Levi
subgroup `B.Levi F` whose two blocks have coprime characteristic polynomials. Put
`γ = B.leviEmbedding F m` and let `C_γ` be its centralizer in `G` (`glCentralizer γ`). Take a
left and right invariant Haar measure `μ_G` on `G`, a left and right invariant Haar measure
`μ_H` on `C_γ`, and a quotient measure `ν` on `C_γ \ G` compatible with them. Let
`a : C_γ \ G → ℂ` be `ν`-integrable, with `x ↦ a(C_γ x)` measurable. Suppose that for every
Haar measure `μ` on the unipotent radical `U = B.unipotentSubgroup F` and every `x ∈ G`,

`∫_U a(C_γ u x) dμ(u) = 0`.

Then `∫_{C_γ \ G} a dν = 0`.

## Proof

This is `integral_leftQuotient_eq_zero_of_unipotent` (module
`Langlands.TraceFormula.LeftQuotientUnipotentVanishing`) for `H = C_γ`, which is closed
(`isClosed_twistedCentralizer`), and for `U` with its Haar measure. The hypotheses of that
theorem are verified as follows.

- `U` is abelian, because a two-block unipotent radical is a vector group
  (`BlockShape.mul_comm_of_mem_unipotentSubgroup`). So its Haar measure is also right
  invariant.
- `C_γ` normalizes `U`. Coprimality of the characteristic polynomials puts `C_γ` inside the
  Levi subgroup (`glCentralizer_le_leviSubgroup`), and the Levi subgroup normalizes the
  unipotent radical (`BlockShape.leviSubgroup_le_normalizer_unipotentSubgroup`).
- For every compact `C ⊆ G`, the elements of `C_γ` lying in `U C` form a relatively compact
  set (`exists_isCompact_glCentralizer_mem_unipotent_mul`, module
  `Langlands.BaseChange.TwoBlockConstantTermOrbitalVanishing`).

## Use

`Langlands.BaseChange.KappaNonellipticOrbitalVanishing` applies the theorem to the weighted
orbit function `x ↦ κ(det x) f(x⁻¹ γ x)` of a test function `f` with vanishing constant terms.
The weight `κ ∘ det` is trivial on `U`. The `U`-integrals are then those of `f` along cosets of
`U`, which vanish. The result is that weighted orbital integrals vanish at regular elements
that are not elliptic.
