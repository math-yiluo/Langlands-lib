# The representations `Λ^q 𝔭⁻ ⊗ E` behind the index density

The module `Langlands.Representation.RealReductive.IndexRepresentation` packages the
representations whose alternating sum of characters is the index density
`RealReductiveGroup.indexDensity` (module `Langlands.Representation.RealReductive.IndexDensity`),
and proves the continuity facts used for it.

## Definitions

Let `P` be a Harish-Chandra pair `(K, 𝔤_ℂ)` with a Hermitian grading `Hg`, so that
`𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻` and `Hg.minusAd k` is `Ad(k)` restricted to `𝔭⁻ = Hg.minus`.

- `HermitianGrading.minusAd_mul`, `HermitianGrading.minusAd_one`: `k ↦ Ad(k)|_{𝔭⁻}` is
  multiplicative, so it is a representation `HermitianGrading.minusAdRep : Representation ℂ K 𝔭⁻`.
- `HermitianGrading.indexRep σK q`: for a representation `σ_K` of `K` on `E`, the
  representation `τ_q(k) = Λ^q Ad(k)|_{𝔭⁻} ⊗ σ_K(k)` of `K` on `⋀[ℂ]^q 𝔭⁻ ⊗[ℂ] E`
  (`indexRep_apply`). Multiplicativity is `exteriorPower.map_comp` with
  `TensorProduct.map_mul`.

## Results

For a linear real reductive group `R` with maximal compact subgroup `K = R.maximalCompact` and a
Hermitian grading `Hg` of `R.harishChandraPair`:

- `indexDensity_coe`: `φ_E(k) = ∑_{q ≤ dim 𝔭⁻} (−1)^q tr τ_q(k⁻¹)` for `k ∈ K`; this is the
  definition of `indexDensity` on `K` rewritten with `indexRep`.
- `continuous_minusAd_coefficient`: every coefficient `k ↦ ℓ(Ad(k) Y)` of `Ad|_{𝔭⁻}` is
  continuous on `K`. The adjoint action of `K` in the Harish-Chandra pair is the complexified
  adjoint action of `G` (`pairAdjoint_eq_complexAdjoint`), whose coefficients are continuous
  (`RealReductiveGroup.continuous_apply_complexAdjoint`); a coefficient on `𝔭⁻` is one on
  `𝔤_ℂ` after composing with a left inverse of the inclusion `𝔭⁻ → 𝔤_ℂ`.
- `continuous_indexRep_coefficient`: if the coefficients `k ↦ ℓ(σ_K(k) e)` are continuous, so
  are those of every `τ_q`.

Three lemmas about families over a topological space `X` serve these:

- `continuous_trace_of_coefficient`: a family `A : X → End(M)` of endomorphisms of a
  finite-dimensional complex space whose coefficients `x ↦ ℓ(A(x) v)` are continuous has
  continuous trace, since the trace is the sum of the diagonal coefficients in a basis.
- `continuous_toMatrix_of_coefficient`: such a family has continuous matrices in every finite
  basis.
- `continuous_tensor_exteriorPower_coefficient`: if `A : X → End(N)` and `B : X → End(E)` have
  continuous coefficients, so does `Λ^q A(x) ⊗ B(x)`. By induction on the tensor and on the
  span of the wedge products `ιMulti`, it suffices to treat `w = (y_1 ∧ ⋯ ∧ y_q) ⊗ e`; expanding
  `A(x) y_i` and `B(x) e` in bases writes `ℓ(Λ^q A(x) ⊗ B(x) w)` as a polynomial in the
  coefficients of `A(x)` and `B(x)`, by multilinearity of `Y ↦ ℓ(ιMulti Y ⊗ e')`.

## Sources

The representations `Λ^q 𝔭⁻ ⊗ E` and the alternating sum of their characters are those of
J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
607–616, §2 (p. 609). The continuity lemmas are elementary and follow no printed source.
