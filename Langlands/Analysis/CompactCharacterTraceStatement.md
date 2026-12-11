# The trace of a character integral on a compact group

The module `Langlands.Analysis.CompactCharacterTraceStatement` defines the proposition
`Langlands.Analysis.CompactCharacterTraceStatement`. This file states the result and does
not prove it.

## Statement

The universes of the group `K` (`uK`) and of the Hilbert space `H` (`uH`) are independent.
The data are:

- a compact topological group `K` (`Group`, `TopologicalSpace`, `IsTopologicalGroup`,
  `CompactSpace`) with its Borel σ-algebra (`MeasurableSpace`, `BorelSpace`) and a
  left-invariant probability measure `μ` (`μ.IsMulLeftInvariant`, `IsProbabilityMeasure μ`);
- a complex Hilbert space `H` (`NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace`);
- a representation `π : K →* (H →L[ℂ] H)` by bounded operators whose action map
  `(k, x) ↦ π(k) x` is continuous on `K × H`; `π` need not be unitary;
- a natural number `d` and a continuous matrix representation
  `τ : K →* Matrix (Fin d) (Fin d) ℂ`;
- the hypothesis that the space `intertwinersOf π d τ` is finite-dimensional. This is the
  Library's space (`Langlands.Analysis.intertwinersOf`, in
  `Langlands.Analysis.CompactGroupAverage`) of the `ℂ`-linear maps `T : (Fin d → ℂ) → H`
  with `T(τ(k) *ᵥ y) = π(k) (T y)` for all `k` and `y`, that is, `Hom_K(τ, π)`.

The conclusion is that there is a bounded operator `T : H →L[ℂ] H` such that

1. `T` is trace class (`Langlands.Analysis.OperatorIdeals.IsTraceClass`);
2. its trace `Langlands.Analysis.OperatorIdeals.operatorTrace T` is
   `dim_ℂ (intertwinersOf π d τ)` (`Module.finrank`, cast to `ℂ`);
3. for every `x ∈ H` the function `k ↦ tr τ(k⁻¹) • π(k) x` is Bochner integrable for `μ`,
   and `T x = ∫_K tr τ(k⁻¹) • π(k) x dμ(k)`.

So the operator `∫_K tr τ(k⁻¹) π(k) dk`, defined vectorwise by Bochner integrals, is bounded,
trace class and of trace `dim Hom_K(τ, π)`. No irreducibility of `τ` is assumed; the trace is
additive in `τ`.

## Origin

J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
607–616, §2, p. 609: for the virtual representation `γ ⊗ ([S⁺] - [S⁻])` of `K` with
character `χ` and an admissible `(𝔤, K)`-module `π`, the operator
`π(ϕ̄) = ∫_K π(k) χ̄(k) dk` is of finite rank, hence has a trace, and for effective `γ` that
trace is `dim Hom_K(γ ⊗ S⁺, π) - dim Hom_K(γ ⊗ S⁻, π)`. Each of the two terms is the
statement here for one genuine representation `τ = γ ⊗ S^±`, and the general virtual case
follows by linearity. Since every finite-dimensional continuous representation of a compact
group is unitarizable, `χ̄(k) = tr τ(k⁻¹)`; the statement uses `tr τ(k⁻¹)` and so needs no
unitary structure on `τ`. Labesse states the result for the admissible module; here the
hypothesis is only that the one space `Hom_K(τ, π)` is finite-dimensional.

The classical reason: for an irreducible `τ` of dimension `d`, `d ∫_K tr τ(k⁻¹) π(k) dk` is
the projection onto the `τ`-isotypic part of `H`, which is the image of
`Hom_K(τ, π) ⊗ ℂ^d` and has dimension `d · dim Hom_K(τ, π)`.

In the Library the statement is the analytic input of the trace of the index measure,
`Langlands.RealReductive.IndexMeasureTraceStatement`, applied to the virtual
representation `∑_q (-1)^q Λ^q 𝔭⁻ ⊗ E` of `K` one degree `q` at a time.

## Proof route

The averaging operator `A g = ∫_K π(k) ∘ g ∘ τ(k⁻¹) dk` on linear maps
`g : ℂ^d → H` takes values in `Hom_K(τ, π)` and fixes it. With the coordinate maps
`C_a x = (y ↦ y_a x)`, the operator of the statement is `x ↦ ∑_a A(C_a x)(e_a)`, so its range
lies in the finite-dimensional span `M` of the values of the intertwiners. On linear maps
`ℂ^d → M`, `A` is a projection onto `Hom_K(τ, π)`, so its trace is `dim Hom_K(τ, π)`;
cycling the trace through `∑_a C_a ∘ ev_a = id` identifies it with the trace of the operator
on `M`. Finite rank gives trace class, and the Hilbert-space trace of an operator with range
in a finite-dimensional subspace is the trace of its restriction there. Boundedness follows
from the uniform bound of `‖π(k)‖` on the compact group (Banach–Steinhaus).
