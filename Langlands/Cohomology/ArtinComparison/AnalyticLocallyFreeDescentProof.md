# Local freeness descends along complex analytification: the proof

Module `Langlands.Cohomology.ArtinComparison.AnalyticLocallyFreeDescentProof`, namespace
`Langlands.Cohomology.ArtinComparison`. It proves `AnalyticLocallyFreeDescentStatement`, stated
in `Langlands.Cohomology.ArtinComparison.AnalyticLocallyFreeDescent`, as the theorem
`analyticLocallyFreeDescent`.

## Source and route

In SGA 1, Exposé XII, Théorème et définition 1.1 (printed pp. 239–240, PDF pp. 255–256)
identifies the completions of the local rings along `O_{X,φ(x)} → O_{X^an,x}` and gives
flatness. Proposition 1.3.1 (printed pp. 241–242, PDF pp. 257–258) proves that analytification
is exact, faithful and conservative. In its proof of faithfulness, faithful flatness detects
vanishing at closed stalks and the Jacobson property gives vanishing of the sheaf.
[SGA 1, recomposed edition (`sga1-arxiv-math-0206203v2`)](https://arxiv.org/pdf/math/0206203v2#page=255)

The statement's Markdown deduces local freeness from those facts. At each closed point,
faithful flatness descends flatness from the free analytic stalk. A finitely presented flat
module over the algebraic local ring is free, and finite presentation extends this freeness
to a Zariski neighbourhood. The Jacobson property gives local freeness at every point.
[Statement and source deduction](AnalyticLocallyFreeDescent.md#relation-to-the-source)

The Lean proof uses finite presentation to choose a matrix near each closed point. Analytic
local freeness determines its pointwise rank, and the Schur complement gives a free cokernel
on a Zariski neighbourhood. The Jacobson property extends local freeness to all scheme points.

## Proof

Let `R` be a smooth complex scheme and `F` a sheaf of modules of finite presentation whose
analytification `F^an` is finite locally free.

1. **Closed points suffice** (`isFiniteLocallyFreeModule_of_closedPoints`). Every point `x` of
   the Jacobson scheme `R.left` specializes to a closed point `z`. Any open containing `z`
   contains `x`.
2. **A presentation near `z`** (`exists_scalarEnd_presentation`). On an open `U` containing
   `z`, `F` is the cokernel of a morphism `free K ⟶ free I` whose matrix consists of
   multiplications by regular functions `a i k` on `U`.
3. **Analytic pointwise rank** (`rank_complexLocalValue_add_eq_card`). Let `x₀` be the complex
   point over `z`, and let `V` be an open set of complex points on which `F^an` is free of some
   rank `d`. Shrink `V` to lie over `U`.
   - Pullback along the analytification morphism, restricted to `U`, is a left adjoint
     (`pullbackOverOpensIso`). It carries the presentation to a presentation of `F^an` over the
     complex points of `U`, whose entries are the analytifications of the `a i k`
     (`transportEnd_pullback_scalarEnd`, `complexLocalValue_res`).
   - Restricting to `V` (`exists_isColimit_overMap_scalarEnd`) and applying
     `rank_holomorphicValue_add_eq_card` shows the following. At every `y ∈ V`, the complex
     matrix `A(y) = (complexLocalValue R U (a i k) y)` has rank `r` with `r + d = |I|`.
4. **A minor and the Schur defect** (`exists_free_nhds_of_closedPoint`).
   - At `x₀` choose an invertible `r × r` minor of `A(x₀)` (`exists_rank_eq_isUnit_det_submatrix`)
     and an equivalence `e : Fin r ⊕ Fin d ≃ I` extending its rows.
   - Let `δ` be the corresponding minor of the matrix `a` of regular functions. On the complex
     points of `V` where `δ` does not vanish, the rank of `A(y)` is at most `r`. So the Schur
     defect of `a`, evaluated at `y`, vanishes there (`schurDefect_eq_zero_of_rank_le`,
     `schurDefect_map`, with `complexEval` the evaluation homomorphism). This set is a
     classical neighbourhood of `x₀`.
5. **Zariski-local vanishing.** `exists_le_res_eq_zero_of_eventually_complexLocalValue_eq_zero`
   gives a Zariski open `W ⊆ U` containing `z` on which every entry of the Schur defect
   restricts to zero. On `W₂ = W ∩ D(δ)` the minor `δ` is a unit (`isUnit_res_basicOpen`). Hence
   the restricted matrix satisfies `Φ = Φ_{·κ} B⁻¹ Φ_{ρ·}`
   (`eq_mul_inv_mul_of_schurDefect_eq_zero`).
6. **Freeness.** Restrict the presentation of step 2 to `W₂`. Then
   `nonempty_free_iso_of_eq_mul_inv_mul` shows that `F` is free of rank `d` on `W₂`, which
   contains `z`.

`isRightAdjoint_pushforward_ringMapOverOpens` supplies the left adjoint of direct image along
the restricted analytification map. `presheaf_map_map_apply` composes restrictions of sections.
