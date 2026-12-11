# Eigenspace decomposition of a `K`-type under `Ω_𝔨 − Z`

Module `Langlands.Representation.RealReductive.KTypeCasimirDecomposition`.

Let `R` be a linear real reductive group, `K = R.maximalCompact`, `Hg` a Hermitian grading
`𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻` of the pair `R.harishChandraPair`, and `a, b : ι → 𝔤_ℂ` (`ι` finite)
such that the tensor `∑ᵢ aᵢ ⊗ bᵢ` is `Ad(K)`-invariant:

`hK : ∀ k, ∑ᵢ Ad(k) aᵢ ⊗ Ad(k) bᵢ = ∑ᵢ aᵢ ⊗ bᵢ`.

From these data the Library builds the element `Ω_𝔨 − Z = Hg.casimirKPart a b` of `U(𝔨_ℂ)`:
`Ω_𝔨` is the image of the `𝔨_ℂ ⊗ 𝔨_ℂ`-component of the tensor and `Z ∈ 𝔨_ℂ` is the bracket of
its `𝔭⁺ ⊗ 𝔭⁻`-component. `Langlands.Archimedean.DolbeaultCasimirVanishingStatement` assumes
that it acts on the coefficient space `E` of the Dolbeault complex by a scalar. This module shows that a
finite-dimensional representation of `K` with differential decomposes into such pieces.

Let `σ_K` be a representation of `K` on a complex vector space `E` with differential
`σ : 𝔨_ℂ → End E` (`R.IsKTypeDifferential σK σ`), and `T = σ(Ω_𝔨 − Z)`, the action of
`Ω_𝔨 − Z` through `UniversalEnvelopingAlgebra.lift ℂ σ`.

## Statements

- `IsKTypeDifferential.map_lift_casimirKPart`: `σ_K(k) T e = T σ_K(k) e` for `k ∈ K`, `e ∈ E`.
- `IsKTypeDifferential.mem_eigenspace_lift_casimirKPart`: every eigenspace `T.eigenspace c`
  (`c ∈ ℂ`, possibly zero) is `σ_K(K)`-stable.
- `IsKTypeDifferential.iSup_eigenspace_lift_casimirKPart`: for `E` finite-dimensional, the
  eigenspaces of `T` span `E`: `⨆ c, T.eigenspace c = ⊤`.
- `IsKTypeDifferential.isInternal_eigenspace_lift_casimirKPart`: for `E` finite-dimensional,
  `E` is the internal direct sum of the eigenspaces of `T` (`DirectSum.IsInternal`). In
  particular `T` is diagonalizable.
- `lift_restrictLieHom_casimirKPart`: on an eigenspace `E_c = T.eigenspace c`, stable under
  `σ(𝔨_ℂ)`, the restricted differential (`restrictLieHom`) sends `Ω_𝔨 − Z` to `c · 1`. This
  holds for any `σ : 𝔨_ℂ → End E` and needs no hypothesis on the tensor.

## Proofs

**Commutation.** `σ_K(k) σ(X) = σ(Ad(k) X) σ_K(k)` for `X ∈ 𝔨_ℂ`
(`IsKTypeDifferential.map_apply_conj`). By `lift_intertwine` this extends to
`σ_K(k) σ(u) = σ(Ad(k) u) σ_K(k)` for `u ∈ U(𝔨_ℂ)`, with `Ad(k)` acting on `U(𝔨_ℂ)` by
`R.harishChandraPair.envelopingAdK k`. The element `Ω_𝔨 − Z` is fixed by this action when the
tensor is `Ad(K)`-invariant (`HermitianGrading.envelopingAdK_casimirKPart`), so
`σ_K(k) T = T σ_K(k)`.

**Stable eigenspaces.** If `T e = c e`, then `T σ_K(k) e = σ_K(k) T e = c σ_K(k) e`.

**The eigenspaces span `E`.** Let `S = ⨆ c, T.eigenspace c`. Each eigenspace is `K`-stable,
hence so is `S`. Since `K` is compact (`R.compactSpace_maximalCompact`) and the matrix
coefficients of `σ_K` are continuous, `S` has a `K`-stable complement `C`
(`CompactUnitary.exists_isCompl_invariant`). `C` is `σ(𝔨_ℂ)`-stable
(`IsKTypeDifferential.apply_mem`), hence `T`-stable (`lift_apply_mem`). If `C ≠ 0`, the
restriction of `T` to the finite-dimensional complex space `C` has an eigenvector `v`
(`Module.End.exists_eigenvalue`); then `v` is an eigenvector of `T` in `C`, so `v ∈ S ∩ C = 0`,
a contradiction. So `C = 0` and `S = E`.

**Direct sum.** Eigenspaces for distinct eigenvalues are independent
(`Module.End.eigenspaces_iSupIndep`); with the previous statement this is
`DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top`.

**Restriction to `E_c`.** The action of `u ∈ U(𝔨_ℂ)` through the restricted differential is
the restriction of `σ(u)` (`coe_lift_restrictLieHom_apply`); on `E_c` the restriction of `T`
is `c · 1` by definition of the eigenspace.
