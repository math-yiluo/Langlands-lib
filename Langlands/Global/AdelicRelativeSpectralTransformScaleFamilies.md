# Transport of families on the relative parameters

The module `Langlands.Global.AdelicRelativeSpectralTransformScaleFamilies` transports families
`(F_i)_{i ∈ I}` of `L²` functions from one choice of coordinates and weights to another,
componentwise. It is used to compare the spectral transform on `[G]` for arbitrary coordinates
`(e i, β i)` with the transform in adapted coordinates (module
`AdelicRelativeSpectralTransformScaleProof`).

## Componentwise transport

Let `H i, H' i` be complex inner product spaces, `J i : H i →L[ℂ] H' i`, and let `μs i, νs i`
be measures with `νs i = c i • μs i`, `c i ≠ ∞`.

- `piLpTransport J hc hν` is the map `(F_i)_i ↦ (J i ∘ F_i)_i` from `⨁ᵢ L²(μs i; H i)` to
  `⨁ᵢ L²(νs i; H' i)` (`PiLp 2`), componentwise `lpTransport` (module
  `AdelicRelativeSpectralTransformRescale`); `piLpTransport_apply` unfolds it.
- `inner_piLpTransport`: if `⟪J i x, J i y⟫ = s i ⟪x, y⟫`, the `i`-th components of
  transported families have inner product `c_i s_i ⟪F_i, G_i⟫` (with `c_i = (c i).toReal`).
- `piLpTransport_leftInverse`: transporting back along maps `J' i` with `J' i ∘ J i = id`, for
  measures `μs i = c' i • νs i`, recovers the family.

## Density

`topologicalClosure_span_eq_top_of_leftInverse`: let `D : V → V'` and `Dinv : V' → V` be
continuous linear maps with `Dinv ∘ D = id`, let `Dinv` map a set `S'` into a set `S`, and let
the span of `S'` be dense. Then the span of `S` is dense. Indeed `Dinv` is surjective, and it
maps the span of `S'` into the span of `S` (`Submodule.span_induction`), hence its closure into
the closure of the span of `S` (`map_mem_closure`).

## Families on the relative parameters

Let `(e i, β i)` and `(e' i, β' i)` be two choices of coordinates and weights for the induced
spaces `H_{P i}` (`inducedHilbertSpace`), let `J i : H_{P i}(e i, β i) →L[ℂ] H_{P i}(e' i, β' i)`,
and let the measures on the relative parameters satisfy
`(n_i⁻¹ κ') λ = c_i (n_i⁻¹ κ) λ`, with `λ = spectralMeasure (m i)`.

- `relativeFamilyTransport J hc hν` is the transport `(F_i)_i ↦ (J i ∘ F_i)_i` from
  `relativeSpectralFamilySpace .. n e β m nP κ` to `relativeSpectralFamilySpace .. n' e' β' m nP κ'`.
  It is `piLpTransport` written for these spaces (`relativeFamilyTransport_apply`).
- `relativeFamilyTransport_mem_relativeSymmetricFamilySpace`: suppose that
  `Mop' i i' t ((e' i)⁻¹ v) ∘ J i = J i' ∘ Mop i i' t ((e i)⁻¹ v)` for every `v` in the full
  parameter space `𝔞_{P i}^*` (`RealCharacterParameter F (P i)`), each operator read in its own
  coordinates. Then transport maps Weyl-compatible families (`relativeSymmetricFamilySpace`
  for `Mop`) to Weyl-compatible families (for `Mop'`). The defining relation
  `F_{i'}(τ y) = M(w, y) F_i(y)` holds almost everywhere. Composing with `J i'` and using the
  hypothesis at the relative parameter `v = er_i(y)` gives the relation for the transported
  family. The null sets
  are controlled by `tendsto_ae_smul_spectralMeasure` (for the measure-preserving `τ`) and
  `ae_spectralMeasure_le_smul`.
- `relativeFamilyTransport_isRelativeSmoothCompactFamily`: if every `J i` is the identity
  almost everywhere on representatives (`hJ`), and the null sets of
  `inducedL2Measure .. e i β i` are null for `inducedL2Measure .. e' i β' i` (`hle`), then
  transport maps a smooth compactly supported family to a smooth compactly supported family
  with the same coefficients `c i j` and vectors `v i j`. Without the first condition this
  fails: with unchanged measures, `J i = 2 · id` commutes with the operators but doubles every
  nonzero family.
- `inner_relativeFamilyTransport`: if `⟪J i x, J i y⟫ = s i ⟪x, y⟫`, the `i`-th components of
  transported families have inner product `c_i s_i ⟪Φ i, Ψ i⟫`.
- `relativeFamilyTransport_leftInverse`: transporting back along `J' i` with
  `J' i ∘ J i = id` recovers the family.
