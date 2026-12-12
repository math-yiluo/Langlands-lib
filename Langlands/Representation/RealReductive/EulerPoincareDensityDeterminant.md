# The determinant factor of the Euler–Poincaré density on `K`

Module: `Langlands.Representation.RealReductive.EulerPoincareDensityDeterminant`, namespace
`Langlands.RealReductive`.

Let `𝔤 = 𝔨 ⊕ 𝔭` be the Cartan decomposition of the real Lie algebra of `G`, `P : 𝔤 → 𝔭` the
projection along `𝔨` and `ι : 𝔭 → 𝔤` the inclusion. For a finite-dimensional Hilbert
representation `F` of `G`, the Euler–Poincaré density (`RealReductiveGroup.eulerPoincareDensity`,
module `EulerPoincareMeasure`) is

`h(g) = tr F(g) · det(1 − P_ℂ ∘ Ad(g⁻¹) ∘ ι_ℂ | 𝔭_ℂ)`.

`RegularizedMeasureOrbitalStatement` writes the determinant at an elliptic `k ∈ K` as
`det(1 − Ad(k) ∘ ι ∘ P | 𝔤)`. This module relates the two forms and computes when the
determinant vanishes. For `k ∈ K`, `Ad(k)` preserves `𝔨` and `𝔭` and is orthogonal for the trace
form `⟨X, Y⟩ = R.lieTraceForm X Y`, for which `𝔨 ⊥ 𝔭`.

The factor on `𝔭` is the one used in Clozel–Labesse, *Orbital integrals and
distributions* (2011), proof of Lemma 3.2, p. 111.

## Results

- `det_one_sub_comp_comm f g` (Sylvester's determinant identity for linear maps):
  `det(1 − g ∘ f) = det(1 − f ∘ g)` for linear maps `f : M → N`, `g : N → M` between
  finite-dimensional vector spaces.
- `eulerPoincareDensity_eq_trace_mul_det F g`:
  `h(g) = tr F(g) · det(1 − P ∘ Ad(g⁻¹) ∘ ι | 𝔭)`, a real determinant on `𝔭`, since the
  complex one is that of the complexification (`complexPProjection_comp_complexAdjoint_baseChange`,
  `LinearMap.det_baseChange`).
- `trace_action_conj F a x`: for `F` finite-dimensional and all `a, x ∈ G`,
  `tr F(a x a⁻¹) = tr F(x)`: the character of `F` is a class function.
- `eulerPoincareDensity_conj F k x`: for `F` finite-dimensional and `k ∈ K`,
  `h(k x k⁻¹) = h(x)`.
- `det_one_sub_adjoint_inv_eq k`: for `k ∈ K`,
  `det(1 − Ad(k) ∘ ι ∘ P | 𝔤) = det(1 − P ∘ Ad(k⁻¹) ∘ ι | 𝔭)`.
- `eulerPoincareDensity_eq_trace_mul_det_lieAlgebra F k`: for `k ∈ K`,
  `h(k) = tr F(k) · det(1 − Ad(k) ∘ ι ∘ P | 𝔤)`, the form of `RegularizedMeasureOrbitalStatement`.
- `det_one_sub_adjoint_comp_projection_ne_zero k hk`: if `Ad(k)` fixes no non-zero vector of
  `𝔭`, then `det(1 − Ad(k) ∘ ι ∘ P | 𝔤) ≠ 0`.
- `det_one_sub_adjoint_inv_eq_zero k hX hX0 hkX` and `eulerPoincareDensity_eq_zero_of_fixed`: if
  `Ad(k) X = X` for some non-zero `X ∈ 𝔭`, then `det(1 − P ∘ Ad(k⁻¹) ∘ ι | 𝔭) = 0` and
  `h(k) = 0`.

## Auxiliary declarations

- `maximalCompactAdjoint_eq_adjoint k`: `R.maximalCompactAdjoint k = R.adjoint k`.
- `projection_adjoint k X`: `P(Ad(k) X) = P(Ad(k) P X)`, as `Ad(k)` maps `𝔨` into `𝔨`.
- `subtype_projection_adjoint k Y`: `ι P(Ad(k) Y) = Ad(k) Y` for `Y ∈ 𝔭`, as `Ad(k)` maps `𝔭`
  into `𝔭`.
- `pAdjoint k`: `Ad(k)` restricted to `𝔭`, `P ∘ Ad(k) ∘ ι`, as a linear automorphism of `𝔭`,
  with `pAdjoint_mul`, `pAdjoint_one` and `pAdjoint_apply`.
- `lieTraceForm_sub_left`, `lieTraceForm_sub_right`, `lieTraceForm_add_left`: additivity of the
  trace form.
- `lieTraceForm_maximalCompactAdjoint_left k x y`: `⟨Ad(k) x, y⟩ = ⟨x, Ad(k⁻¹) y⟩`.
- `lieTraceForm_projection_right x y`: `⟨x, ι P y⟩ = ⟨ι P x, ι P y⟩`; and
  `lieTraceForm_projection x y`: `⟨x, ι P y⟩ = ⟨ι P x, y⟩`.
- `det_eq_of_lieTraceForm_adjoint h`: endomorphisms `T`, `S` of `𝔤` with
  `⟨x, T y⟩ = ⟨S x, y⟩` for all `x, y` have the same determinant.

## Proofs

- *Conjugation invariance.* The trace factor is invariant by `tr(AB) = tr(BA)`, as
  `F(a x a⁻¹) = F(a) F(x) F(a)⁻¹` (`trace_action_conj`). On `𝔭`,
  `P ∘ Ad((k x k⁻¹)⁻¹) ∘ ι = A_k ∘ (P ∘ Ad(x⁻¹) ∘ ι) ∘ A_k⁻¹` with `A_k = pAdjoint k`, by
  `projection_adjoint` and `subtype_projection_adjoint`; the determinant is invariant under
  conjugation (`LinearMap.det_conj`).
- *`det_eq_of_lieTraceForm_adjoint`.* Take a basis `Y` of `𝔤` orthonormal for the trace form
  (`exists_adapted_orthonormal_basis`, module `CasimirElement`). Coordinates are inner products
  (`repr_eq_lieTraceForm`), so the matrix of `S` is the transpose of that of `T`, and
  `Matrix.det_transpose` applies.
- *`det_one_sub_adjoint_inv_eq`.* Sylvester's identity with `f = P ∘ Ad(k⁻¹)` and `g = ι` gives
  `det(1 − P ∘ Ad(k⁻¹) ∘ ι | 𝔭) = det(1 − ι ∘ P ∘ Ad(k⁻¹) | 𝔤)`. The maps
  `1 − ι ∘ P ∘ Ad(k⁻¹)` and `1 − Ad(k) ∘ ι ∘ P` are adjoint for the trace form, by
  `lieTraceForm_maximalCompactAdjoint_left` and the symmetry of `ι ∘ P`
  (`lieTraceForm_projection`, from `𝔨 ⊥ 𝔭`: `lieTraceForm_eq_zero_of_mem`).
- *Non-vanishing.* If `x − Ad(k) ι P x = 0`, then `x = Ad(k) ι P x ∈ 𝔭`, so `ι P x = x` and
  `Ad(k) x = x`; hence `x = 0`. The kernel of `1 − Ad(k) ∘ ι ∘ P` is trivial, and
  `LinearMap.det_eq_zero_iff_ker_ne_bot` applies.
- *Vanishing.* If `Ad(k) X = X`, then `Ad(k⁻¹) X = X` and `X ∈ 𝔭` is a non-zero vector in the
  kernel of `1 − P ∘ Ad(k⁻¹) ∘ ι`.
