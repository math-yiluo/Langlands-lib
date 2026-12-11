# Averaging an inner product over a compact group

Module: `Langlands.Analysis.CompactAveragedInner`, namespace
`Langlands.Analysis.CompactAveragedInner`.

This internal module carries out the classical averaging argument (Weyl's unitarian trick):
a bounded representation of a compact group on a Hilbert space becomes unitary for an
equivalent inner product, obtained by averaging the given one over the group. Here only the
Hilbert-space structure is replaced; no representation-theoretic structure is built on the
new space. Knapp, *Representation Theory of Semisimple Groups* (1986), Chapter VIII, §2,
printed p. 207 (PDF p. 221), includes in the definition of an admissible representation that
`π(K)` acts by unitary operators. The Library's `IsAdmissibleLC` does not ask this, and the
averaged inner product supplies it when it is needed.

`K` is a compact topological group with a Borel probability measure `μ`, and
`σ : K →* (E →L[ℂ] E)` is an action on a complex Hilbert space `E` that is jointly continuous
as a map `K × E → E`. The joint continuity enters through the instance argument
`Fact (Continuous fun p : K × E => σ p.1 p.2)`.

## Declarations

- `AveragedSpace σ μ`: a type synonym of `E`, with the inner product
  `averagedInner σ μ x y = ∫ ⟪σ(k⁻¹) x, σ(k⁻¹) y⟫ dμ(k)` (`instance core`, then the normed
  group and inner product space structures from `InnerProductSpace.Core`).
- `toAveraged σ μ : E ≃ₗ[ℂ] AveragedSpace σ μ`: the identity of the underlying vector spaces;
  `inner_toAveraged` evaluates the new inner product.
- `exists_norm_le`: by the uniform boundedness principle (Banach–Steinhaus) and compactness of
  `K`, there is `C > 0` with `‖σ(k) x‖ ≤ C ‖x‖` for all `k`, `x`.
- `averaged_bounds`: for such `C`, `(‖x‖ / C)² ≤ ⟪x, x⟫' ≤ (C ‖x‖)²`.
  Hence the averaged inner product is positive definite and its norm is equivalent to the norm
  of `E`.
- `toAveragedL σ μ : E ≃L[ℂ] AveragedSpace σ μ`: the identity as a bounded linear isomorphism
  with bounded inverse (`LinearEquiv.toContinuousLinearEquivOfBounds`). The instance
  `CompleteSpace (AveragedSpace σ μ)` follows, since completeness transfers along the uniform
  embedding.
- `inner_toAveraged_map`: if `μ` is left invariant, `⟪σ(k) x, σ(k) y⟫' = ⟪x, y⟫'`. This is the
  change of variables `k' ↦ k⁻¹ k'` in the defining integral (`integral_mul_left_eq_self`).
