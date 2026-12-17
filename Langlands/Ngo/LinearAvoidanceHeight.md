# Height of a closed cone avoiding a linear subspace

Module `Langlands.Ngo.LinearAvoidanceHeight`.

This module proves a statement of commutative algebra about the affine space
`Spec (Sym_k W)` of a finite-dimensional vector space `W` over a field `k`: a closed cone
that meets an `m`-dimensional linear subspace only at the origin has codimension at least
`m` at each of its points. In the study of the regular locus of a Lie algebra it gives the
bound on local dimensions at nonregular points (the cone of nonregular elements meets a
suitable three-dimensional subspace only at `0`); it is the affine form of the classical
fact that a projective variety of codimension `< m` meets every linear subspace of
dimension `m - 1`, compare Hartshorne, *Algebraic Geometry*, I, Theorem 7.2 (projective
dimension theorem).

## Points with values in a field

For a field extension `K` of `k` (in the same universe as `W`) and a linear map
`φ : W →ₗ[k] K`, `evalPoint k W φ` is the point of `Spec (Sym_k W)` given by the kernel of
the evaluation `SymmetricAlgebra.lift φ : Sym_k W →ₐ[k] K`. The statements quantify over all
such points, so "stable under scaling" and "meets the subspace only at the origin" are
statements about points with values in arbitrary field extensions.

## Main statements

Throughout, `k` is a field, `W` is a finite-dimensional `k`-vector space, and `Z` is a
subset of `PrimeSpectrum (SymmetricAlgebra k W)`.

- `le_height_of_avoids k W Z hZ hscale v havoid P hP : (m : ℕ∞) ≤ P.asIdeal.height`.
  Hypotheses: `Z` is closed (`hZ`); `Z` is stable under nonzero scaling (`hscale`: for
  every field extension `K`, linear map `φ : W →ₗ[k] K` and `c ≠ 0` in `K`, if
  `evalPoint k W φ ∈ Z` then `evalPoint k W (c • φ) ∈ Z`); `v : Fin m → (W →ₗ[k] k)`
  satisfies `havoid`: for every field extension `K` and `a : Fin m → K`, if
  `evalPoint k W (∑ i, a i • (Algebra.linearMap k K).comp (v i)) ∈ Z` then `a = 0`.
  The conclusion holds for every `P ∈ Z`.
- `three_le_height_of_avoids`: the case `m = 3`, with conclusion `3 ≤ P.asIdeal.height`.
- `three_le_ringKrullDim_localization_of_avoids`: under the same hypotheses,
  `3 ≤ ringKrullDim (Localization.AtPrime P.asIdeal)`.

Supporting results: `ringKrullDim_symmetricAlgebra` (`dim Sym_k W = dim_k W`), the
instances `Algebra.FiniteType k (SymmetricAlgebra k W)` and
`IsNoetherianRing (SymmetricAlgebra k W)`, `lift_comp_ι_eq`, `lift_comp_eq`,
`evalPoint_asIdeal_comp_ι`, `evalPoint_comp_injective`.

## Proof

Fix `P ∈ Z` and let `κ` be its residue field and `φ : W → κ` the corresponding point, so
that `evalPoint k W φ = P`.

1. *The line through `P`.* `lineMap φ : Sym_k W →ₐ[k] κ[X]` sends `w` to `X · φ(w)`; its
   kernel `Q` (`linePoint φ`) is the generic point of the line through `P` and the origin.
   Evaluating at `X = 1` gives `Q ≤ P` (`ker_lineMap_le`), evaluating at `X = 0` gives
   `Q ≤ ker(augmentation)` (`ker_lineMap_le_ker_algebraMapInv`). Taking
   `K = Frac κ[X]` and `c = X` in `hscale` shows `Q ∈ Z` (`linePoint_mem`). Since `Z` is
   closed, every point specializing from `Q` lies in `Z`.
2. *The cut.* Let `A = Sym_k W ⧸ Q`, with augmentation `ε : A → k`, and
   `B = A[t_1, …, t_m]`. For a basis `w_1, …, w_n` of `W` consider the `n` elements
   `w_j − ∑ i, t_i v_i(w_j)` of `B` (`cutGen`), and the maximal ideal `𝔪` of `B` at the
   origin, the kernel of `cutOrigin m ε : B → k` (`ε` on `A`, `t_i ↦ 0`). The theorem
   `ker_cutOrigin_le` shows that every prime `𝔮 ⊇ (cutGen)` contains `𝔪`: in the residue
   field `L` of `𝔮`, the composite `Sym_k W → A → B → L` is the point
   `∑ i, t_i · v_i`, which specializes from `Q` and hence lies in `Z`; by `havoid` all
   `t_i` vanish in `L`, so `B → L` factors through `cutOrigin`, and `𝔪 ≤ 𝔮`. Hence `𝔪` is
   a minimal prime over `n` elements, and Krull's height theorem
   (`Ideal.height_le_card_of_mem_minimalPrimes_span_finset`) gives `ht 𝔪 ≤ n`
   (`height_ker_cutOrigin_le`).
3. *Dimension count.* For a domain `T` of finite type over `k` and a prime `q`,
   `dim T = ht q + dim (T ⧸ q)`
   (`Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient`).
   Applied to `B` and `𝔪` (with `B ⧸ 𝔪 ≅ k` of dimension `0`) and
   `dim B = dim A + m` (`MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite`), this
   gives `dim A + m = ht 𝔪 ≤ n` (`ringKrullDim_add_le`). Applied to `Sym_k W` and `Q` it
   gives `n = ht Q + dim A`. Hence `m ≤ ht Q ≤ ht P`
   (`natCast_le_of_dimension_count`, `Ideal.height_mono`).

The cut lemmas are stated for an arbitrary `k`-algebra `A` with a surjection
`ρ : Sym_k W →ₐ[k] A` and an augmentation `ε` with `ε ∘ ρ` the augmentation of
`Sym_k W`; the main theorem applies them to `ρ = Ideal.Quotient.mkₐ k Q`.
