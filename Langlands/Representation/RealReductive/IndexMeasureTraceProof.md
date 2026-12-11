# The trace of the index measure: proof

The module `Langlands.Representation.RealReductive.IndexMeasureTraceProof` proves
`Langlands.RealReductive.IndexMeasureTraceStatement` as the theorem
`Langlands.RealReductive.indexMeasureTrace`. For a linear real reductive group `R` with
maximal compact subgroup `K`, a Hermitian grading `𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻` of its
Harish-Chandra pair, a finite-dimensional representation `σ_K` of `K` on `E` with differential
`σ` (`R.IsKTypeDifferential σK σ`), and an admissible Hilbert representation `π` of `G` with
Harish-Chandra module `(ρ, dπ)` on `V_K`, it shows that every Dolbeault cochain space
`C^q(V; E)` is finite-dimensional and that `∫_K φ_E(k) π(k) dk` (`dk` the Haar measure of
mass one) is trace class with trace the Dolbeault index `I(V; E) = ∑_q (−1)^q dim C^q(V; E)`.

## Auxiliary results

All in the namespace `Langlands.RealReductive`, stated for arbitrary groups.

- `matrixRep B τ`: the matrix representation `k ↦ [τ(k)]_B` of a representation `τ` in a
  basis `B`; `matrixRep_mulVec` computes `[τ(k)]_B y` in coordinates, and `trace_matrixRep`
  gives `tr [τ(k)]_B = tr τ(k)` (Mathlib's `LinearMap.trace_eq_matrix_trace`).
- `intertwinersMatrixEquiv`: let `π` act on `H`, and let `ι : V_K → H` be injective, intertwine
  a representation `ρ` on `V_K` with `π`, and have image containing every vector whose
  translates `π(k) v` span a finite-dimensional space. Then every space `S` of maps
  `f : W → V_K` characterised as the `K`-intertwiners from `τ` to `ρ` is isomorphic to
  `Analysis.intertwinersOf π d [τ]_B`, by `f ↦ ι ∘ f ∘ B`. The map is injective since `ι` is;
  it is surjective because every value `T(y)` of an intertwiner `T : ℂ^d → H` has its
  translates `π(k) T(y) = T([τ(k)]_B y)` in the finite-dimensional range of `T`, hence lies in
  the image of `ι`.
- `exists_characterIntegral_of_intertwiners`: for a compact group `K` with Haar probability
  measure, a jointly continuous representation `π` on a Hilbert space all of whose spaces of
  matrix intertwiners are finite-dimensional, `ι`, `ρ` as above, and a representation `τ` on a
  finite-dimensional space `W` with continuous coefficients, the space `S` of
  `K`-intertwiners `W → V_K` is finite-dimensional, and `x ↦ ∫_K tr τ(k⁻¹) π(k) x dk` is a
  trace-class operator with trace `dim S`. This is
  `Langlands.Analysis.compactCharacterTrace` applied to the continuous matrix representation
  `[τ]_B`, transported along `intertwinersMatrixEquiv`.
- `hasTraceOn_of_finset_sum`: if `f = ∑_i a_i g_i` on a subgroup `H` and each `g_i`
  integrates `π` over `H` to a trace-class operator `T_i` of trace `t_i` (in the sense of
  `HasTraceOn`), then `f` integrates `π` to `∑_i a_i T_i`, which is trace class with trace
  `∑_i a_i t_i` (`isTraceClass_add`, `isTraceClass_smul`, `operatorTrace_add`,
  `operatorTrace_smul`, and linearity of the Bochner integral).

## Proof of the theorem

Let `τ_q = HermitianGrading.indexRep σK q`, the representation `Λ^q Ad|_{𝔭⁻} ⊗ σ_K` of `K` on
`Λ^q 𝔭⁻ ⊗ E`, and `V_K = harishChandraSpace R π` with its inclusion `ι` into the Hilbert
space. The hypotheses of `exists_characterIntegral_of_intertwiners` hold:

- the restriction of `π` to `K` is jointly continuous, since `π` is;
- admissibility (`IsAdmissibleLC`) gives finite-dimensional spaces of matrix intertwiners;
- `ρ` is the restriction of `π` (first clause of `IsHarishChandraModuleOf`);
- every `K`-finite vector lies in `V_K`: for admissible `π`, `V_K` is the space of `K`-finite
  vectors (`harishChandraSpace_eq_kFiniteVectors`, with `mem_kFiniteVectors_iff`);
- the coefficients of `τ_q` are continuous (`continuous_indexRep_coefficient`, from the
  continuity of the coefficients of `σ_K` in `IsKTypeDifferential`).

With `S = HermitianGrading.indexIntertwiners ρ σK q`, this gives for each `q` a trace-class
operator `T_q = ∫_K tr τ_q(k⁻¹) π(k) dk` of trace `dim S`. By
`HermitianGrading.dolbeaultCochainsEquiv` of the module `DolbeaultCochainIntertwiners`
(applicable because the pair is compatible, `harishChandraPair_isCompatible`, and the
derivatives of `ρ` and `σ_K` along tangent curves are `dπ` and `σ`, by `IsGKModule` and
`IsKTypeDifferential`), `C^q(V; E) ≅ S`, so `C^q(V; E)` is finite-dimensional and
`tr T_q = dim C^q(V; E)`. Finally `φ_E(k) = ∑_q (−1)^q tr τ_q(k⁻¹)` on `K`
(`indexDensity_coe`), and `hasTraceOn_of_finset_sum` with `a_q = (−1)^q` gives the trace
`∑_q (−1)^q dim C^q(V; E) = I(V; E)`.

## Sources

J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
607–616, §2, p. 609, states that the measure `φ_E dk` acts on admissible representations by a
finite-rank operator whose trace is the index, as recorded in `IndexMeasureTraceStatement.md`.
The proof here, by the trace of character integrals on `K`
(`CompactCharacterTraceStatement.md`), follows no printed source.
