# Orbit kernels of invariant forms on admissible blocks

Let `b : Block F n` be a block of `GL_n(F)`, `F = ℝ` or `ℂ` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`), `K = unitaryCompact F n`,
and `h` a `K`-invariant positive form on the `K`-finite functions `b.KFinite`
(`InvariantPositiveForm b.gkRep`). For a Haar measure `μK` on `K`, the main theorem is

```
Block.exists_orbitFunctional_inner (hb : IsAdmissibleGKModule b.gkRep) h u :
  ∃ θ : GL_n(F) →₀ C(K, ℂ), ∀ v, h.inner u v = orbitFunctional μK θ v
```

where `orbitFunctional μK θ φ = ∑_y ∫_K θ(y)(k) φ(y k) dk` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficients`). This is
part (i) of `BlockMatrixCoefficientStatement`; it uses only admissibility, not irreducibility
or the skew symmetry of `h`.

## Declarations

- `Block.compactRep`: right translation by `K ⊆ GL_n(F)` on `b.KFinite`, i.e. `b.gkRep`
  composed with `unitaryCompactMatrix F n : K →* Matrix.unitaryGroup (Fin n) F` (the target is
  `O(n)` for `F = ℝ` and `U(n)` for `F = ℂ`). Its vectors are `K`-finite
  (`isFiniteVector_compactRep`) and its coefficients continuous (`continuous_compactRep`).
- `Block.unitaryMatrixCompact`, the inverse of `unitaryCompactMatrix F n`, continuous.
- `Block.isAdmissibleGKModule_comp`: let `φ : K' →* K` have a section `ψ : K →* K'` that is a
  continuous group homomorphism with `φ ∘ ψ = id`. Then admissibility of `ρ` gives
  admissibility of `ρ ∘ φ`: for a continuous representation `τ` of `K'`, `τ ∘ ψ` is a
  continuous representation of `K`, and each space of intertwiners
  `gkIntertwiners (ρ ∘ φ) d τ` lies in `gkIntertwiners ρ d (τ ∘ ψ)`. A section that is only a
  continuous map would not do, since `τ ∘ ψ` need not be multiplicative. With
  `isAdmissibleGKModule_compactRep` the action of `K` on an admissible block is admissible.
- `Block.coefficient ℓ`, `Block.orbitCoefficient u α`: the coefficient functions
  `k ↦ ℓ(R(k⁻¹) w)` in `C(K, ℂ)`, for a functional `ℓ` on `b.KFinite` or `α` on the orbit span
  of `u`; they are `K`-finite for the left regular representation
  (`isFiniteVector_orbitCoefficient`).
- `Block.gram μK u`: the Gram pairing `(β, α) ↦ ∫_K conj(c_β(k)) c_α(k) dk` of the coefficients
  of functionals on the (finite-dimensional) orbit span of `u`.
- `Block.exists_orbitCoefficient_repr`, `Block.inner_eq_integral`,
  `Block.orbitFunctional_single`, `Block.orbitFunctional_finset_sum`: the steps of the proof
  below.

## Proof

The proof avoids `K`-types and characters and uses a single weight on `K`.

1. *A reproducing weight.* Let `S` be the span of the orbit `R(K) u`, finite-dimensional because
   `u` is `K`-finite. There is a functional `γ` on `S` with `α(u) = ∫_K conj(c_γ(k)) c_α(k) dk`
   for every functional `α` on `S` (`exists_orbitCoefficient_repr`). Otherwise evaluation at
   `u` is not in the range of the Gram map, and since `S` is finite-dimensional there is a
   functional `f` on `S` with `f(u) ≠ 0` on which every `gram β` vanishes. In particular
   `∫_K |c_f(k)|² dk = gram f f = 0`, while `c_f(1) = f(u) ≠ 0`, contradicting the positivity of
   the integral of a nonzero continuous nonnegative function against a Haar measure.
2. *The form as a weighted average.* Applying this to `α = conj h(·, v)` restricted to `S` and
   using the `K`-invariance of `h` gives `h(u, v) = ∫_K c(k) h(u, R(k) v) dk` with
   `c = c_γ` (`inner_eq_integral`).
3. *Finite-dimensional range.* The weight `c` is a `K`-finite continuous function, so by the
   Library's `exists_finiteDimensional_algebraicCompactAverage` (module
   `Langlands.Representation.NormalizedIntertwining.Archimedean.FiniteCompactAverage`) and the
   admissibility of the action of `K`, the algebraic averages `A v = ∫_K c(k) R(k) v dk` of all
   `v` lie in one finite-dimensional subspace `E` of `b.KFinite`, and
   `ℓ(A v) = ∫_K c(k) ℓ(R(k) v) dk` for every functional `ℓ` (`dual_algebraicCompactAverage`).
4. *Point evaluations.* Point evaluations separate the functions of `E`, so the functional
   `h(u, ·)` on `E` is a finite combination `∑_i a_i φ(p_i)` of point evaluations
   (`exists_sum_of_separating`, module
   `Langlands.Representation.Archimedean.PrincipalSeriesGKModule`).
5. Combining, `h(u, v) = h(u, A v) = ∑_i a_i (A v)(p_i) = ∑_i a_i ∫_K c(k) v(p_i k) dk`, which is
   `orbitFunctional μK θ v` for `θ = ∑_i single p_i (a_i • c)`.

## Sources

The statement is part (i) of the proposition `BlockMatrixCoefficientStatement`, whose Markdown
page describes the argument through `K`-isotypic projections. The proof here replaces the
characters of the `K`-types of `u` by the single reproducing weight `c` of step 1, which needs
only the finite-dimensionality of the orbit span of `u` and the positivity of Haar measure.
