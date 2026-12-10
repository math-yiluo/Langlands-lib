# Lifting sections near cubes

Module `Langlands.Analysis.SeveralComplex.CartanCube.LiftStep`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

The general lemmas on sheaves and on arrays need no finiteness; the results on cubes in `σ → ℂ` (`LiftStage`, `exists_next_stage` and their auxiliaries) assume the coordinate type `σ` finite (`[Fintype σ]`).

For a morphism `p : G.Hom F` of sheaves of modules over a function sheaf (module `HolSheaf`),
`LocSurj p Y` states that `p` is locally surjective over the open set `Y`: for every open
`V ≤ Y`, every section `f` of `F` over `V` and every `x ∈ V`, there are an open `W ≤ V`
containing `x` and a section `s` of `G` over `W` with `p s = f` over `W`. This module provides the
single steps of the lifting of sections along an exhaustion by cubes (module `Exhaustion`).

## Results

- `Generates.map`: if `p` is locally surjective over `Y`, `U ≤ Y` and `g` generates `G` over `U`,
  then the images `p gᵢ` generate `F` over `U`.
- `exists_lift_near`: if `p` is locally surjective over `Y`, `K ⊆ Y`, `HasGens G K` and
  `HasSyz F K` (module `EngineDefs`), then for every open `V ⊇ K` and every section `t` of `F`
  over `V` there are an open `W ≤ V` with `K ⊆ W`, `W ≤ Y`, and a section `s` of `G` over `W`
  with `p s = t` over `W`.
- `kerVal`, `kerMk`: the inclusion of the kernel `CSheaf.ker p` into `G` and its partial inverse
  (`kerVal_kerMk`, `app_kerVal`, `kerVal_res`); `InSpan.kerVal`: a combination in the kernel is
  a combination in `G`.
- Arrays as rectangular matrices: `mm` (product), `mv` (action on vectors), `idLike` (ones on the
  diagonal), with `mm_assoc`, `mv_mm`, `idLike_mm`, `mm_idLike`, `idLike_mv`, `mv_zero`,
  `mv_tsum`, the norm bound `norm_mv_le`, and holomorphy of products (`differentiableOn_mm`,
  `differentiableOn_mv`).
- `transProd k a j m`: for matrix-valued maps `a m : E → Fin (k m) → Fin (k (m+1)) → ℂ` and
  `j ≤ m`, the product `a j · a (j+1) ⋯ a (m-1)`, which is `idLike` for `m = j`. (For `m < j`
  the recursion returns some other array, which is never used.) Lemmas: `transProd_self`,
  `transProd_succ`, `mm_transProd` (`a j · transProd k a (j+1) m = transProd k a j m` for `j < m`)
  and `differentiableOn_transProd`.
- `LiftStage C p t m`: an open `W` with `(C m).toSet ⊆ W ≤ Y` and a section `T` of `G` over `W`
  with `p T = t` over `W`, for a section `t` of `F` over `Y` and cubes `C : ℕ → Cube σ`.
- `exists_next_stage`. Let `p` be locally surjective over `Y`, `(C m).toSet ⊆ (C (m+1)).toSet ⊆ Y`,
  `HasGens G (C (m+1)).toSet`, `HasSyz F (C (m+1)).toSet` and `HasSyz (CSheaf.ker p) (C m).toSet`.
  Let `ν : Fin k → (CSheaf.ker p).M U` generate the kernel over an open `U ⊇ (C (m+1)).toSet`, let
  `ε > 0` and let `S : LiftStage C p t m`. Then there are `S' : LiftStage C p t (m+1)`, an open
  `D ⊇ (C m).toSet` inside `S.W`, `S'.W` and `U`, and a map `d : (σ → ℂ) → Fin k → ℂ`
  holomorphic on `D` with `‖d z‖ ≤ ε` on `(C m).toSet` and `S'.T - S.T = ∑ᵢ dᵢ • νᵢ` over `D`.

## Proofs

- `Generates.map`: a section of `F` lifts locally to `G`, the lift is locally a combination of
  `g`, and applying `p` gives a combination of the `p gᵢ`.
- `exists_lift_near`: by `HasGens G K`, sections `g` generate `G` near `K`; their images
  generate `F` there (`Generates.map`), so `HasSyz F K` writes `t = ∑ aᵢ p gᵢ` near `K`, and
  `s = ∑ aᵢ gᵢ` is a lift.
- `exists_next_stage`: `exists_lift_near` on `C (m+1)` gives a lift `T₁` near `C (m+1)`. Near
  `C m`, `T₁ - S.T` lies in the kernel, so by `HasSyz` for the kernel it equals `∑ cᵢ νᵢ` with
  holomorphic `c` near `C m`. The Runge approximation `exists_differentiable_approx` gives an
  entire `e` with `‖c - e‖ ≤ ε` on `C m`; then `T' = T₁ - ∑ eᵢ νᵢ` is a lift near `C (m+1)`
  and `T' - S.T = ∑ (cᵢ - eᵢ) νᵢ` near `C m`, so `d = c - e`.
