# Holomorphic germs vanishing on a reduced closed subscheme: proof

This module proves `ClosedImmersionVanishingGermsStatement` (Serre, *Géométrie algébrique et
géométrie analytique*, n° 6, Proposition 4) as `closedImmersionVanishingGerms`.

The setting: `X`, `P` are complex schemes, `X` reduced, `P` locally of finite type, and
`i : X ⟶ P` a closed immersion. Let `h` be complex analytic at a complex point `y` of `P` and
vanish on the complex points of `X` near `y`. Then near `y`, `h = ∑ g_k · a_k`, where:

- the `a_k` are sections over a Zariski open containing `y` whose restrictions to `X` vanish;
- the `g_k` are complex analytic at `y`.

The analytic input is the analytic Nullstellensatz for radical ideals of `ℂ[x_1, …, x_n]`
(the affine case of Proposition 4),
`Langlands.Analysis.ConvergentPowerSeries.exists_eventuallyEq_sum_of_isRadical`.

## Supporting lemmas

- `exists_ringPoint_comp_openOverι` (private), `complexLocalValue_symm_openOverι`: complex
  points of a Zariski open `V` come from complex points of the open subscheme `openOver ℂ P V`.
  The private lemma states the lift as a composition `q ≫ openOverι ℂ P V = z` of ring points.
  It has the same content as `exists_complexPoint_openOverι` in
  `Langlands.Cohomology.ArtinComparison.ProperCocycleSectionsReduction`, which states the lift
  through the point map of `schemePointTopCatFunctor`. At a point of `openOver ℂ P V`, the
  value of a section is the regular evaluation of its image in the coordinate ring.
- `exists_mem_nhds_of_generators`: let `c_1, …, c_n` generate the coordinate ring of an affine
  open `V`. Near a point of `V`, the complex points of `V` are controlled by the values
  `(c_j(z))_j`. Neighbourhoods of the point contain all points of `V` whose values lie in a
  neighbourhood in `ℂ^n`. The proof uses:
  - `finiteCoordinateEmbedding_proof`: a finite generating family gives an embedding of the
    algebra points;
  - `affineSchemePointHomeomorph` and `schemePointTopology_eq_affine`;
  - `isOpenEmbedding_openOverι`.
- `mem_range_complexPointMap_of_mem_range`: a complex point whose scheme point is in the image of
  a morphism locally of finite type is the image of a complex point
  (`Langlands.GroupScheme.exists_rationalPoint_lift_of_mem_range`).
- `complexPointToScheme_mem_range`: let `w` be a complex point of an affine open `V` at which
  every section over `V` vanishing on `X` takes the value `0`. Then the scheme point of `w` lies
  in the image of `i`. The image of a closed immersion is closed and equals the support of its
  ideal sheaf (`Scheme.Hom.support_ker`). Over `V` this support is the zero locus of the kernel
  of `i.app V`. A section that does not vanish at `w` is nonzero on its basic open
  (`complexLocalValue_ne_zero_of_mem_basicOpen`).

## Proof of `closedImmersionVanishingGerms`

1. **Chart.** By definition of `IsComplexAnalyticAt`, near `y`, `h = F(a_1, …, a_m)` for
   sections `a_k` over a Zariski open `U ∋ y` and `F` analytic. Choose an affine open
   `V ⊆ U` containing `y`. The coordinate ring of `V` is a finitely generated `ℂ`-algebra, since
   `P` is locally of finite type. Take generators together with the restrictions of the `a_k`:
   a family `c : Fin (r + m) → Γ(V)`, whose last `m` members are the restrictions of the `a_k`.
   Write `ev z = (c_j(z))_j`.
2. **The ideal.** `J` is the ideal of polynomials `f` with `f(c)` vanishing on `X`, that is, the
   kernel of `ℂ[x] → Γ(V) → Γ(X, i⁻¹ V)`. It is radical because `X` is reduced. Near `y`,
   `h = F̃ ∘ ev`, where `F̃(x) = F(x_{r+1}, …, x_{r+m})` is analytic at `ev y`.
3. **Vanishing on `V(J)`.** Let `x ∈ ℂ^n` be near `ev y` with all elements of `J` vanishing at
   `x`.
   - Evaluation at `x` kills the relations of `c`, so it defines a `ℂ`-algebra point of `Γ(V)`
     (`AlgHom.liftOfSurjective`). This gives a complex point `w` of `V` with `ev w = x`.
   - Every section over `V` vanishing on `X` is `f(c)` with `f ∈ J`, so it vanishes at `w`. By the
     lemmas above, `w` is the image of a complex point of `X`.
   - `w` is near `y` by `exists_mem_nhds_of_generators`. Hence `F̃ x = h w = 0`.
4. **Nullstellensatz.** `exists_eventuallyEq_sum_of_isRadical` gives, near `ev y`,
   `F̃ = ∑ g̃_k · f_k` with `f_k ∈ J` and `g̃_k` analytic at `ev y`.
5. **Conclusion.** Take `U' = V`, `a_k = f_k(c)` and `g_k = g̃_k ∘ ev`.
   - `i.app V (a_k) = 0` because `f_k ∈ J`.
   - Each `g_k` is complex analytic at `y` by the definition of `IsComplexAnalyticAt`, with the
     sections `c_j`.
   - The value of `f_k(c)` at `z ∈ V` is `f_k(ev z)`. So `h = ∑ g_k · a_k` near `y`, using the
     continuity of `ev` at `y` (`continuousAt_complexLocalValue`).
