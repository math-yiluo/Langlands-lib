# Traces of `K`-finite measures on `K`

Module `Langlands.Representation.RealReductive.KFiniteDensityTrace`.

Let `K` be a compact group with Haar measure `dk` of total mass one and `π` an admissible
representation on a Hilbert space `H`. For a continuous function `φ` on `K` whose left
translates span a finite-dimensional space, the operator `π(φ dk) = ∫_K φ(k) π(k) dk` is
trace class. The reason is classical: `φ` is a matrix coefficient of a finite-dimensional
continuous representation `τ` of `K`, so `π(φ dk)` takes values in the sum of the
`τ`-isotypic parts of `H` (the values of the intertwiners from `τ` into `π`), which is
finite-dimensional when `π` is admissible. The Library expresses admissibility as
`IsAdmissibleLC`: every space of intertwiners from a continuous matrix representation of `K`
into `π` is finite-dimensional.

## Statements

In namespace `Langlands.Analysis.CompactCharacterTrace` (for a compact group `K` with a
left-invariant probability measure `μ`, and a jointly continuous representation `π` of `K`
on a Hilbert space `H`):

- `continuous_densityIntegrand`: for continuous `φ`, `k ↦ φ(k) π(k) x` is continuous.
- `densityIntegral`: for continuous `φ`, the bounded operator `x ↦ ∫_K φ(k) π(k) x dμ(k)`;
  `densityIntegral_apply` gives its value.
- `mulVec_basisVec_apply`: `(M e_b)_a = M_{ab}` for the standard basis vectors `e_b` of the
  Library's `basisVec`.
- `densityIntegral_mem`: if `τ` is a continuous matrix representation of `K` and
  `φ(k) = ∑_{a,b} c_{ab} τ(k⁻¹)_{ab}` for all `k`, then every value of `densityIntegral` lies
  in `valueSpace π τ`, the span of the values `S e_a` of the intertwiners `S` from `τ` to `π`.
- `exists_isTraceClass_of_matrixCoefficient`: under the same hypotheses, and if the space
  `intertwinersOf π d τ` is finite-dimensional, there is a trace-class `T` with
  `T x = ∫_K φ(k) π(k) x dμ(k)`, the integrand being integrable, for every `x`.
- `leftTranslate k`: the linear map `ψ ↦ (x ↦ ψ(k⁻¹ x))` on `C(K, ℂ)`.
- `translate hφ k`: the translate `x ↦ φ(k x)` of a continuous `φ`, in `C(K, ℂ)`;
  `translateSpan hφ`: the span of these translates.
- `leftTranslate_mem_translateSpan`: `translateSpan hφ` is stable under left translation.
- `translateRep hφ`: the representation of `K` on `translateSpan hφ` by left translation.
- `fg_translateSpan`: if the functions `x ↦ φ(k x)` span a finitely generated subspace of
  `K → ℂ`, then `translateSpan hφ` is finitely generated.
- `continuous_translateRep_apply`: for compact `K` and finite-dimensional `translateSpan hφ`,
  the matrix coefficients `k ↦ ℓ(translateRep hφ k w)` are continuous.
- `exists_matrixCoefficient`: for compact `K`, a continuous `φ` whose translates
  `x ↦ φ(k x)` span a finitely generated subspace of `K → ℂ` is a matrix coefficient
  `φ(k) = ∑_{a,b} c_{ab} τ(k⁻¹)_{ab}` of a continuous matrix representation `τ` of `K`.

In namespace `Langlands.RealReductive`:

- `exists_hasTraceOn_maximalCompact_of_isKFiniteDensity`: for a real reductive group `R`, an
  admissible Hilbert representation `V` of `G` (`IsAdmissibleLC V.action R.maximalCompact`)
  and a `K`-finite density `h` on `K = R.maximalCompact` (`R.IsKFiniteDensity h`: `h` is
  continuous on `K` and its translates `x ↦ h(k x)` on `K` span a finite-dimensional space),
  there is `c ∈ ℂ` with `HasTraceOn V.action R.maximalCompact R.maximalCompactHaar h c`, that
  is, `∫_K h(k) π(k) dk` is a trace-class operator (of trace `c`).

## Proofs

**The operator.** `densityIntegral` is built like the Library's `charIntegral`: the integral
is linear in `x`, and it is bounded by `sup |φ| · sup_k ‖π(k)‖ · ‖x‖`, where `sup_k ‖π(k)‖`
is finite by the uniform boundedness principle (`banach_steinhaus`), since each orbit
`k ↦ π(k) x` is bounded on the compact group `K`.

**Values in the intertwiner values.** With `C_a x = (y ↦ y_a x)` (`coordSmul`) and the
average `avg g y = ∫_K π(k) g(τ(k⁻¹) y) dk` of `CompactCharacterTrace`,
`avg (C_a x) e_b = ∫_K τ(k⁻¹)_{ab} π(k) x dk`. Hence, if `φ(k) = ∑_{a,b} c_{ab} τ(k⁻¹)_{ab}`,
then `∫_K φ(k) π(k) x dk = ∑_{a,b} c_{ab} avg (C_a x) e_b`, after exchanging the finite sums
with the integral. Each `avg (C_a x)` is an intertwiner (`avgI`), so each term lies in
`valueSpace π τ` (`apply_mem_valueSpace`). That space is finite-dimensional when the
intertwiners are (`finiteDimensional_valueSpace`), and an operator with values in a
finite-dimensional subspace is trace class (`isTraceClass_of_range_le`).

**Matrix coefficients.** The translates `ψ_k = (x ↦ φ(k x))` are continuous, and
`leftTranslate k ψ_j = ψ_{j k⁻¹}`, so their span `W = translateSpan hφ` in `C(K, ℂ)` is
stable under left translation, which is a representation `ρ` of `K` on `W`
(`ρ(k k') = ρ(k) ρ(k')` since `(k k')⁻¹ x = k'⁻¹ (k⁻¹ x)`). The coercion `C(K, ℂ) → (K → ℂ)` is
injective and maps `W` onto the span of the functions `x ↦ φ(k x)`, so `W` is finitely
generated (`Submodule.fg_of_fg_map_injective`), hence finite-dimensional. For `w ∈ W`, the
map `k ↦ ρ(k) w` into `C(K, ℂ)` is the curried form of the continuous function
`(k, x) ↦ w(k⁻¹ x)` on `K × K` (`ContinuousMap.curry`), hence continuous for the topology of
uniform convergence, which is the norm topology of `C(K, ℂ)` for compact `K`; every linear
functional on the finite-dimensional normed space `W` is continuous, so the matrix
coefficients of `ρ` are continuous. In a basis `B` of `W`, the matrix representation
`τ = matrixRep B ρ` (of the Library's `IndexMeasureTraceProof`) is therefore continuous.
Finally, with `φ₀ = ψ_1 ∈ W`, `φ(k) = (ρ(k⁻¹) φ₀)(1)`; expanding `ρ(k⁻¹) φ₀` in the basis `B`
with `LinearMap.toMatrix_mulVec_repr` gives
`φ(k) = ∑_{a,b} (B.repr φ₀)_b · B_a(1) · τ(k⁻¹)_{ab}`.

**Real reductive groups.** For an admissible Hilbert representation `V`, the restriction of
`V.action` to `K = R.maximalCompact` is jointly continuous, and the spaces of intertwiners
from continuous matrix representations of `K` are finite-dimensional
(`finiteDimensional_intertwinersOf`). The `K`-finite density `h` restricted to `K` is a
matrix coefficient by `exists_matrixCoefficient`, and
`exists_isTraceClass_of_matrixCoefficient` gives a trace-class operator `T` integrating
`h(k) π(k)` against `R.maximalCompactHaar`; `HasTraceOn` holds with `c = operatorTrace T`.
