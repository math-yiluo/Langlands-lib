# Traces on the multiplicity space of a matrix type

Module `Langlands.Representation.Archimedean.IsotypicMultiplicityTrace` (namespace
`Langlands.Archimedean`). For a representation `π` of a group `G` on a complex Hilbert space
`E`, unitary on a subgroup `K`, and a unitary irreducible matrix representation `τ` of `K` of
dimension `d ≠ 0`, it compares the trace of an operator `Y` commuting with `π(K)`, cut down to
the closed `τ`-isotypic subspace `E_τ`, with the trace of the operator `Y` induces on the
multiplicity space `P` of the module `Langlands.Representation.Archimedean.IsotypicMultiplicitySpace`:
`tr(Y ∘ pr_{E_τ}) = d · tr(Y_P)`. For an integrated operator `Y = ∫ f(a) π(j a) dν(a)` of a group
`A` whose image commutes with `K`, the induced operator is the integrated action of `A` on `P`.

## Setting

`π : G →* (E →L[ℂ] E)` with `E` complete, `K : Subgroup G`, `τ : K →* Matrix (Fin d) (Fin d) ℂ`.
The hypotheses are those of `natCast_mul_inner_apply` in `IsotypicMultiplicitySpace`:
`hu : ∀ k v w, ⟪π k v, π k w⟫ = ⟪v, w⟫` (unitarity of `π` on `K`),
`hτu : ∀ k, τ k ∈ Matrix.unitaryGroup (Fin d) ℂ`, and `hτi`: every subspace of `Fin d → ℂ` stable
under all `τ k` is `⊥` or `⊤`. Write `P = multiplicitySpace π K τ` (the tuples `(x_i)` in
`PiLp 2 (fun _ : Fin d => E)` with `π(k) x_j = ∑_i τ(k)_{ij} x_i`) and
`E_τ = Langlands.Analysis.isotypicSubspace π K d τ` (the closure of the sum of the ranges of all
`K`-intertwiners `ℂ^d → E`); `pr_{E_τ}` is its orthogonal projection `E_τ.starProjection`.
Traces are the Library's `operatorTrace` and `IsTraceClass`
(`Langlands.Analysis.OperatorIdeals`).

## Statements

- `coordinateMap π K τ i : P →L[ℂ] E`, `x ↦ √d · x_i` (`coordinateMap_apply`), and its range
  `coordinateRange π K τ i`.
- `inner_coordinateMap` (under `hu`, `hτu`, `hτi`):
  `⟪V_i x, V_l y⟫ = if i = l then ⟪x, y⟫ else 0` for `V_i = coordinateMap π K τ i`. Hence
  `coordinateIsometry` (each `V_i` as a linear isometry), `coordinateEquiv` (the linear isometric
  equivalence of `P` with `coordinateRange π K τ i`, `coordinateEquiv_apply`) and
  `completeSpace_coordinateRange`.
- `coordinateMap_mem_isotypicSubspace`, `coordinateRange_le_isotypicSubspace`: the ranges lie in
  `E_τ`. `isotypicSubspace_le`: `E_τ` lies in the closure of `⨆ i, coordinateRange π K τ i`.
- `inducedOperator Y hY : P →L[ℂ] P` for `Y : E →L[ℂ] E` with
  `hY : ∀ k v, π k (Y v) = Y (π k v)`: the operator `(x_i) ↦ (Y x_i)` (`inducedOperator_apply`);
  `coordinateMap_inducedOperator`: `V_i ∘ Y_P = Y ∘ V_i`.
- `coordinateSummand π K τ : Option (Fin d) → Submodule ℂ E`: `none ↦ E_τᗮ`,
  `some i ↦ coordinateRange π K τ i`.
- `trace_comp_starProjection` (**main theorem**): assume `hu`, `hτu`, `hτi`, `d ≠ 0`, `hY`, and
  that `Y ∘L E_τ.starProjection` is trace class. Then `inducedOperator Y hY` is trace class and
  `operatorTrace (Y ∘L E_τ.starProjection) = d * operatorTrace (inducedOperator Y hY)`.
- Integrated operators (section `Integrated`): `A` is a group with a measurable space structure
  and a measure `ν`, `j : A →* G` with `hcomm : ∀ a k, j a * k = k * j a`, `f : A → ℂ`, and
  `Y : E →L[ℂ] E` satisfies
  `hYf : ∀ v, Integrable (fun a => f a • π (j a) v) ν ∧ Y v = ∫ a, f a • π (j a) v ∂ν`.
  - `integral_commute`: `π k (Y v) = Y (π k v)`.
  - `inducedOperator_eq_integral`: for `x : P`, the function
    `a ↦ f a • multiplicityAction π K τ j hcomm a x` is integrable and
    `inducedOperator Y (integral_commute …) x = ∫ a, f a • multiplicityAction π K τ j hcomm a x ∂ν`.
  - `exists_integral_trace_multiplicityAction`: under `hu`, `hτu`, `hτi`, `d ≠ 0`, `hYf` and
    trace-class `Y ∘L E_τ.starProjection`, there is a trace-class `T : P →L[ℂ] P` with
    `d * operatorTrace T = operatorTrace (Y ∘L E_τ.starProjection)` and, for every `x`,
    integrable `a ↦ f a • multiplicityAction π K τ j hcomm a x` with
    `T x = ∫ a, f a • multiplicityAction π K τ j hcomm a x ∂ν`.

No integrability or measurability of `π` beyond `hYf` is assumed, and `K` need not be compact.

## Proof

- Isometries: by `natCast_mul_inner_apply`, `d · ⟪x_i, y_l⟫ = δ_{il} ⟪x, y⟫` for `x, y ∈ P`, and
  `⟪√d x_i, √d y_l⟫ = d · ⟪x_i, y_l⟫`. The range of a linear isometry from the complete space
  `P` is complete.
- `V_i x ∈ E_τ`: for `x ∈ P`, `v ↦ ∑_i v_i x_i` is a `K`-intertwiner
  (`multiplicitySpaceEquiv` of `IsotypicMultiplicitySpace`) taking the standard basis vector
  `e_i` to `x_i`. Conversely the range of an intertwiner `T` consists of the vectors
  `T v = ∑_i v_i x_i` with `x = multiplicitySpaceEquiv.symm T`, and
  `x_i = V_i(√d⁻¹ · x)` (here `d ≠ 0` because `i : Fin d` exists).
- The Hilbert sum: the family `coordinateSummand` is orthogonal (`E_τᗮ` is orthogonal to `E_τ`,
  which contains every range; two distinct ranges are orthogonal by `inner_coordinateMap`) and
  its closed sum is `E` (`E = E_τ ⊔ E_τᗮ` and `isotypicSubspace_le`), so it is a Hilbert sum
  (`IsHilbertSum.mkInternal`).
- The trace: by part 2 of the Library's `hilbertSumTrace`
  (`Langlands.Analysis.OperatorIdeals.HilbertSumTraceStatement`), the trace of
  `B = Y ∘ pr_{E_τ}` is the sum of the traces of its compressions to the summands, each of which
  is trace class. The compression to `E_τᗮ` is `0`, since `pr_{E_τ}` kills `E_τᗮ`. On the range
  of `V_i`, `pr_{E_τ}` is the identity and `Y V_i = V_i Y_P`, so the compression is the conjugate
  `isometryConj (coordinateEquiv i) Y_P` of `Y_P` by the isometric equivalence of `P` with that
  range. By `isTraceClass_isometryConj` (applied to the inverse equivalence, with
  `isometryConj_symm`) `Y_P` is trace class, and by `operatorTrace_isometryConj` each of the `d`
  compressions has trace `tr Y_P` (module `Langlands.Analysis.OperatorTraceIsometry`).
- Integrated operators: `π k` passes under the Bochner integral
  (`ContinuousLinearMap.integral_comp_comm`) and commutes with every `π (j a)`
  (`multiplicityAction_commute`). The integrand `a ↦ f a • a x` in `P` is integrable because its
  image under the isometric inclusion `P → E^d` is (`LipschitzWith.integrable_comp_iff_of_antilipschitz`),
  which holds coordinatewise (`Integrable.of_eval_piLp`), the `i`-th coordinate being the
  integrand `a ↦ f a • π (j a) x_i` of `hYf`. The integral commutes with the inclusion
  (`LinearIsometry.integral_comp_comm`) and with evaluation at `i` (`eval_integral_piLp`), so its
  `i`-th coordinate is `∫ f(a) π(j a) x_i dν(a) = Y x_i`.

## Provenance

This is derived content: the trace identity behind the factorization of characters of a
unitary representation of a product `A × K`, `K` compact, restricted to a `K`-type. Let
`U : P ⊗ ℂ^d → E_τ` be the evaluation identification `x ⊗ e_i ↦ V_i x`, with
`V_i = coordinateMap π K τ i`: the ranges of the isometries `V_i` are orthogonal, lie in `E_τ`
and have a closed sum containing `E_τ`. Since `V_i ∘ Y_P = Y ∘ V_i`, the restriction of `Y` to
`E_τ` corresponds under `U` to `Y_P ⊗ id_{ℂ^d}`, so if `Y ∘ pr_{E_τ}` is trace class its trace
is `d · tr(Y_P)`. The module proves this without forming the tensor product, by the coordinate
isometries `V_i` and the Library's trace along Hilbert sums.

Under additional hypotheses, the projection `pr_{E_τ}` is a Haar average. The Library's
`compactAverage_isotypicWeight` (module
`Langlands.Representation.Archimedean.CompactIsotypicProjection`, after Knapp, *Representation
theory of semisimple groups*, 1986, Theorem 1.12(e)) assumes that `G` is a topological group,
that `K` is compact and second countable with a Borel probability measure `ν` invariant under
left multiplication and inversion, that `(k, v) ↦ π(k) v` is jointly continuous on `K × E`, and
that `τ` is continuous, unitary and irreducible, with `π` unitary on `K`. It then identifies
`pr_{E_τ}` with `v ↦ ∫ d · conj(tr τ(k)) π(k) v dν(k)`. Without such continuity hypotheses this
integrand need not be Bochner integrable, so the averaging formula is not available in the
generality of this module. This module does not use that description: its statements are about
`pr_{E_τ} = E_τ.starProjection` directly.

A related abstract statement in the Library is
`Langlands.TraceFormula.L2Factorization.operatorTrace_compression_comp` (module
`Langlands.TraceFormula.L2Factorization.MultiplicitySpace`), a trace factorization for a
multiplicity space defined through bounded intertwiners from a given irreducible invariant
subspace.
