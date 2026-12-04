# Interval spectral components from the Gram classes of a cuspidal datum of `GL_n`

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumIntervalComponentFromGram` works in
the namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. Its main theorem is

- `generalLinearCuspidalDatumIntervalComponent_of_gramClass`:
  `GeneralLinearCuspidalDatumGramClassStatement → GeneralLinearCuspidalDatumIntervalComponentStatement`.

The Gram-class form of the spectral decomposition of Mœglin–Waldspurger (§II.3) for one
cuspidal datum (`Langlands.Automorphic.GeneralLinearCuspidalDatumGramClassStatement`) thus
implies the interval-component statement used at unramified places
(`Langlands.Automorphic.GeneralLinearCuspidalDatumIntervalComponentStatement`). Neither
statement is proved here.

## Proof of the main theorem

Let `y` be a vector of `L²` and `v` a vector of the packet space with `⟪v, y⟫ ≠ 0`. Take the
classes `Ω` and families `f ω` given by the Gram-class statement.

1. **Choice of a class.** The packet space lies in the closure of
   `span (⋃ ω, range (f ω)) = ⨆ ω, span (range (f ω))` (`Submodule.span_iUnion`). By
   `Langlands.Analysis.exists_mem_inner_ne_zero_of_le_closure_iSup`, some vector `v′` of some
   `span (range (f ω))` has `⟪v′, y⟫ ≠ 0`. Write `D` for the closed span of the `f ω n`.
2. **The map `B`.** For that class, the Gram-class statement gives the grouping
   `(l, m, c, e, hsize)`, the presentations `Q`, the Haar measure `dz` and the measurable
   kernel field `K` with integrable diagonal and `⟪f ω i, f ω j⟫ = ∫ K z i j dz`.
   `Langlands.Analysis.exists_invariantGramComponent` gives a continuous linear map
   `B : L² → L²(dz; ℓ²(ℕ, ℂ))` with three properties. First, `B y ≠ 0` whenever some vector of
   `D` is not orthogonal to `y`; this gives item 1 of the interval-component statement.
   Second, `B (R x) = 0` whenever `B x = 0` and `R` preserves `Dᗮ`. Third, an eigenvector
   transfer property: let `A₀`, `A` be bounded operators preserving `Dᗮ` with
   `A₀ (f n) = f (τ n)` and `A (f n) = f (σ n)`, and suppose the kernel rows satisfy
   `K z (σ n) j = conj (c z) K z (τ n) j` almost everywhere, with `c` measurable and bounded.
   Then every `x` with `A₀ x = x` and `A x = t • x` satisfies `c z • B x z = t • B x z`
   almost everywhere.
3. **Invariant kernel.** `canonicalL2RightAction_mem_orthogonal` shows that right translations
   preserve `Dᗮ`. It applies `map_mem_orthogonal_of_inner_map`, whose hypotheses are that the
   translations preserve inner products and norms (`inner_canonicalL2RightAction`,
   `norm_canonicalL2RightAction`) and carry each `f ω n` into `D`. The proof uses
   `map_mem_topologicalClosure_span` and the adjoint criterion
   `Langlands.Analysis.map_mem_orthogonal_of_adjoint` with `R(g)* = R(g⁻¹)`. The second property
   of `B` then gives item 2.
4. **Hecke equations.** At a finite place `p` outside the exceptional sets, the Gram-class
   statement gives interval Satake parameters `a` with the required Speh multisets. Let `x` be a
   smooth vector fixed by `GL_{r+1}(𝒪_p)` with `T_i x = c_i(t) x`, and fix `i`.
   `ae_smul_eq_of_standardHeckeElement` applies the eigenvector transfer property with:
   - `A₀ = W.starProjection`, the orthogonal projection to the closed subspace `W` of fixed
     vectors (`isClosed_fixedVectors_canonicalL2LocalAction`). Item 3 of the Gram-class
     statement gives `A₀ (f n) = f (τ n)`;
   - `A = (∑_j a_j • U_j) ∘ A₀`. Here `U_j` is the local action of the sample point `g_j`, a
     right translation (`canonicalL2LocalAction_apply_eq`, `exists_continuousLinearMap_canonicalL2LocalAction`).
     The sample points `g_j` and coefficients `a_j` are those of
     `Langlands.Hecke.fixedLevelActionSamples`. On fixed smooth vectors, `T_i` is
     `∑_j a_j • U_j` (`coe_smoothSphericalHeckeAction_eq_sum`, from
     `Langlands.Hecke.fixedLevelActionSamples_action`), so `A (f n) = T_i (f (τ n)) = f (σ n)`
     by the Hecke clause of the Gram-class statement;
   - `c z = c_i(intervalEigenvalues … z)`, continuous by
     `continuous_standardHeckeScalar_intervalEigenvalues` and bounded by
     `exists_norm_standardHeckeScalar_intervalEigenvalues_le`.

   The abstract lemma `ae_smul_eq_of_sum_smul` checks the remaining hypotheses. `A₀` preserves
   `Dᗮ` because it is self-adjoint and carries each `f n` into `D`. Each `U_j` preserves `Dᗮ`
   by step 3, hence so does `A`. Finally `A₀ x = x` and `A x = c_i(t) x`. The conclusion
   `c_i(intervalEigenvalues … z) • B x z = c_i(t) • B x z` almost everywhere is item 3 of the
   interval-component statement.

## Auxiliary results

- `map_mem_topologicalClosure_span`: a bounded operator carrying each member of a family into
  its closed span preserves the closed span.
- `eulerPolynomial_intervalEigenvalues`, `elementaryCoefficient_intervalEigenvalues`: the Euler
  polynomial and the signed elementary symmetric coefficients of the translated interval
  parameters, written as products over the entries `a_{i,u} · phase_i(z)`.
- `continuous_standardHeckeScalar_intervalEigenvalues`,
  `exists_norm_standardHeckeScalar_intervalEigenvalues_le`: each standard spherical Hecke scalar
  of the translated interval parameters is continuous and bounded in `z`. The phases
  `intervalPhase` are exponentials of real multiples of `i`, so they have absolute value one.
- `coe_mem_fixedVectors_of_smoothPart`, `exists_smoothPart_fixed_eq`: a fixed vector of the smooth
  part is fixed in the original representation. Conversely, a vector fixed by a subgroup that
  contains an open subgroup is a fixed vector of the smooth part.
