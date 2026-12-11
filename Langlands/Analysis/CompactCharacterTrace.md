# The trace of a character integral on a compact group: proof

The module `Langlands.Analysis.CompactCharacterTrace` proves
`Langlands.Analysis.CompactCharacterTraceStatement` as the theorem
`Langlands.Analysis.compactCharacterTrace`. Let `K` be a compact group with a left-invariant
Haar probability measure `μ`, `π` a representation of `K` on a complex Hilbert space `H` with
`(k, x) ↦ π(k) x` continuous, `τ : K →* Matrix (Fin d) (Fin d) ℂ` continuous, and
`I = intertwinersOf π d τ = Hom_K(τ, π)` finite-dimensional. The operator is
`T x = ∫_K tr τ(k⁻¹) • π(k) x dμ(k)`; the claim is that `T` is bounded, trace class, and
`operatorTrace T = dim I`. No Hausdorff or countability hypothesis on `K` is used.

## Analytic part

- `integrable_of_continuous`: a continuous function on a compact space is integrable for a
  finite measure (Mathlib's `Continuous.integrable_of_hasCompactSupport`). Every integrand
  below is continuous by the joint continuity of `π` and the continuity of `τ`, so all the
  integrals are Bochner integrals of integrable functions.
- `charIntegral`: `T` is a linear map, and it is bounded. By Banach–Steinhaus
  (`banach_steinhaus`) the operators `π(k)` are uniformly bounded, since each orbit
  `k ↦ π(k) x` is continuous on the compact group. The function `k ↦ tr τ(k⁻¹)` is bounded
  too, so `‖T x‖ ≤ C B ‖x‖` (`norm_integral_le_of_norm_le_const`).

## The averaging operator

For a linear map `g : ℂ^d → H`, `avg g y = ∫_K π(k) g(τ(k⁻¹) y) dμ(k)`.

- `avg_mem`: `avg g` is an intertwiner. `π(h)` commutes with the integral
  (`ContinuousLinearMap.integral_comp_comm`). The substitution `k ↦ h k`, allowed by left
  invariance (`integral_mul_left_eq_self`), turns `avg g (τ(h) y)` into
  `∫ π(h k) g(τ(k⁻¹) y) dk = π(h) (avg g y)`.
- `avg_eq_self`: if `g` is an intertwiner then `π(k) g(τ(k⁻¹) y) = g(y)`. The integrand is
  constant and `μ` is a probability measure, so `avg g = g`.
- `avgI` is `avg` as a linear map into `I`.

## Reduction to the intertwiners

Let `e_a` be the standard basis of `ℂ^d` (`basisVec`) and `C_a x = (y ↦ y_a • x)`
(`coordSmul`). Then `(avg (C_a x)) e_a = ∫ τ(k⁻¹)_{aa} • π(k) x dk`, and summing over `a` gives
`T x = ∑_a (avg (C_a x)) e_a` (`charIntegral_eq_sum`). Moreover `∑_a C_a (S e_a) = S` for every
linear map `S : ℂ^d → H` (`sum_coordSmul`).

Let `W` (`valueSpace`) be the span of the vectors `S e_a`, for `S ∈ I` and all `a`. It is the
finite supremum of the ranges of the maps `S ↦ S e_a` on the finite-dimensional space `I`,
hence finite-dimensional (`finiteDimensional_valueSpace`). The formula for `T` shows that the
range of `T` lies in `W` (`charIntegral_mem`). Put

- `u_a : I → W`, `u_a S = S e_a` (`evalAt`);
- `v_a : W → I`, `v_a w = avg (C_a w)` (`avgAt`).

On `W`, `T = ∑_a u_a ∘ v_a` (`charIntegral_restrict`). By cyclicity of the trace of linear
maps between finite-dimensional spaces (`LinearMap.trace_comp_comm'`),

```
tr(T|_W) = ∑_a tr_W(u_a ∘ v_a) = ∑_a tr_I(v_a ∘ u_a) = tr_I(∑_a v_a ∘ u_a).
```

For `S ∈ I`, `∑_a v_a(u_a S) = avg(∑_a C_a(S e_a)) = avg S = S`. So `∑_a v_a ∘ u_a` is the
identity of `I`, and its trace is `dim I` (`trace_restrict`).

## Trace class and the Hilbert-space trace

- `isTraceClass_of_range_le`: an operator `X` whose range lies in a finite-dimensional
  subspace `W` is trace class. It factors as `W ↪ E` after `id_W` after the corestriction of
  `X` to `W`. The identity of the finite-dimensional Hilbert space `W` is trace class
  (`isTraceClass_of_finiteDimensional`), and trace-class operators form an ideal
  (`isTraceClass_sandwich`).
- The Library's `Langlands.TraceFormula.IsotypicTrace.operatorTrace_eq_trace_of_range` holds
  for a trace-class operator whose range lies in a finite-dimensional subspace and which acts
  there as an endomorphism `L`. It identifies the operator trace with the linear-algebra trace
  of `L`. With `L = ∑_a u_a ∘ v_a` this gives `operatorTrace T = tr(T|_W) = dim I`.

## Sources

J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
607–616, §2, p. 609, states that `∫_K π(k) χ̄(k) dk` is of finite rank and has trace
`dim Hom_K(γ ⊗ S⁺, π) - dim Hom_K(γ ⊗ S⁻, π)`; see `CompactCharacterTraceStatement.md`. Labesse
gives no proof there. The route above, averaging into `Hom_K(τ, π)` and cycling the trace
through the evaluation maps, is the standard argument for isotypic projections of compact
groups, written for a single, possibly reducible, `τ`.
