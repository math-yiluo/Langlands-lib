# Index functions from regularized central measures: proof

Module `Langlands.Representation.RealReductive.IndexFunctionFromRegularizedMeasureProof`.

The theorem `indexFunctionFromRegularizedMeasure R` proves
`IndexFunctionFromRegularizedMeasureStatement R`: the existence of smooth bi-`K`-finite
functions with the traces of a central measure on `K` (`RegularizedMeasureExistenceStatement`),
the trace of the index measure (`IndexMeasureTraceStatement`) and the description of the index
density (`IndexDensityStatement`) imply the existence of index functions
(`IndexFunctionExistenceStatement`). The argument follows Labesse (1991, §2, Propositions 4
and 5), in the Dolbeault form of the index.

## Traces of sums

For a representation `π : G → (V →L[ℂ] V)` on a Hilbert space, a subgroup `H` with a measure
`μ`, and test functions `f : G → ℂ`, the module first proves:

- `HasTraceOn.congr`: `HasTraceOn π H μ f c` only depends on `f` restricted to `H`;
- `hasTraceOn_zero`: the zero function has trace `0` (integrated operator `0`);
- `HasTraceOn.add`: if `f, f'` have traces `c, c'`, then `f + f'` has trace `c + c'`: the sum
  of the integrated operators is trace class (`isTraceClass_add`) with the sum of the traces
  (`operatorTrace_add`), and the integrals add (`integral_add`);
- `HasTraceOn.finsetSum`: the same for a finite sum, by induction on the finite set.

## Proof of the implication

Assume the three statements, the hypotheses `R.IsConnectedRealPoints`, `ConnectedSpace G`,
`R.zeroGroup = ⊤`, and fix a Hermitian grading `Hg`, a finite-dimensional representation `σ_K`
of `K` on `E` with differential `σ`, a Haar measure `μ` on `R.zeroGroup` and a neighbourhood
`W` of `K`.

**The Casimir tensor.** Take a basis `Y` of `𝔤`, orthonormal for the trace form and adapted
to `𝔤 = 𝔨₀ ⊕ 𝔭` with signs `s` (`exists_adapted_orthonormal_basis`), and let
`aₐ = sₐ (1 ⊗ Yₐ)`, `bₐ = 1 ⊗ Yₐ` (`casimirLeft`, `casimirRight`). The tensor `∑ₐ aₐ ⊗ bₐ` is
symmetric, `𝔤_ℂ`-invariant and `Ad(K)`-invariant, and `∑ₐ π(aₐ) π(bₐ) = π(Ω)` for the Casimir
element `Ω = R.casimir Y s` (module `CasimirTensorData`).

**Decomposition of `E`.** Let `T = σ(Ω_𝔨 − Z)` with `Ω_𝔨 − Z = Hg.casimirKPart a b`. Its
eigenspaces `E_c = T.eigenspace c` are `K`-stable, and `E` is their internal direct sum
(module `KTypeCasimirDecomposition`). The set of `c` with `E_c ≠ 0` is the finite set of
eigenvalues of `T` (`Module.End.finite_hasEigenvalue`); call it `S`. On each `E_c`, the
restrictions `σ_{K,c}` and `σ_c` of `σ_K` and `σ` satisfy `IsKTypeDifferential`
(`IsKTypeDifferential.restrict`) and `σ_c(Ω_𝔨 − Z) = c · 1`
(`lift_restrictLieHom_casimirKPart`).

**One regularization for each eigenvalue.** Fix `c ∈ ℂ` and let `φ_c` be the index density of
`(E_c, σ_{K,c})`. By `IndexDensityStatement`, `φ_c` is continuous on `K` (the matrix
coefficients of `σ_{K,c}` are continuous), a class function on `K` and `K`-finite on `K`. Let
`V` be an admissible Hilbert representation with irreducible Harish-Chandra module `(ρ, dπ)`
on which `dπ(Ω)` is a scalar `c' ≠ c`. Then `∑ₐ dπ(aₐ) dπ(bₐ) − c = dπ(Ω) − c = (c' − c) · 1`
is bijective, and `dolbeaultCasimirVanishing` (with the covariance
`ρ(k) dπ(X) = dπ(Ad(k) X) ρ(k)` of the Harish-Chandra module) gives `I(V; E_c) = 0`, as the
Dolbeault cochain spaces are finite-dimensional by `IndexMeasureTraceStatement`. By
`IndexMeasureTraceStatement` again, `φ_c dk` has trace `I(V; E_c) = 0` on `V`. This is the
hypothesis of `RegularizedMeasureExistenceStatement` for `φ_c` and `c`, which gives a smooth,
compactly supported, bi-`K`-finite `f_c` with support in `W` such that on every admissible `V`
of finite length, `φ_c dk` and `f_c` have a common trace `t_c(V)`.

**The index function.** Put `f = ∑_{c ∈ S} f_c`.

- `f` is smooth (`contMDiff_finsetSum`).
- `tsupport f ⊆ ⋃_{c ∈ S} tsupport f_c`, a finite union of compact subsets of `W`; so `f` has
  compact support and `tsupport f ⊆ W`.
- The two-sided `K`-translates of `f` lie in the sum over `c ∈ S` of the spans of the
  translates of the `f_c`, which is finitely generated (`Submodule.fg_biSup`); a subspace of a
  finitely generated space over the field `ℂ` is finitely generated (`Submodule.FG.of_le`).

Let `V` be admissible of finite length. By `HasTraceOn.finsetSum`, `f` has trace
`∑_{c ∈ S} t_c(V)` on `V`, and so has `(∑_{c ∈ S} φ_c) dk`. On `K`,

`φ_E(k) = tr σ_K(k⁻¹) · det(1 − Ad(k⁻¹) | 𝔭⁻) = ∑_{c ∈ S} tr σ_{K,c}(k⁻¹) · det(1 − Ad(k⁻¹) | 𝔭⁻) = ∑_{c ∈ S} φ_c(k)`

by `IndexDensityStatement` (a) for `E` and for each `E_c`, and the additivity of the trace
over the direct sum decomposition of `E` (`LinearMap.trace_eq_sum_trace_restrict'`, applied to
`σ_K(k⁻¹)`, which preserves every `E_c`). So `φ_E dk` has trace `∑_{c ∈ S} t_c(V)`
(`HasTraceOn.congr`). It also has trace `I(V; E)` by `IndexMeasureTraceStatement`, and the
trace is unique (`HasTraceOn.unique`), so `I(V; E) = ∑_{c ∈ S} t_c(V)` and `f` has trace
`I(V; E)` on `V`.

## Source

J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
607–616, §2, Propositions 4 and 5.
