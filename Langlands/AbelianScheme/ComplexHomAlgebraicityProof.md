# Algebraicity of period-preserving linear maps of complex exponentials (proof)

Module `Langlands.AbelianScheme.ComplexHomAlgebraicityProof`, namespace
`Langlands.AbelianScheme`. The module proves the proposition
`ComplexHomAlgebraicityStatement` of the module
`Langlands.AbelianScheme.ComplexHomAlgebraicityStatement`:

```text
theorem complexHomAlgebraicity : ComplexHomAlgebraicityStatement
```

Let `A` and `B` be abelian schemes over `ComplexBase = Spec ℂ` with complex exponentials
`EA` and `EB`, and let `f : (Fin EA.dimension → ℂ) →ₗ[ℂ] (Fin EB.dimension → ℂ)` carry
`EA.periodLattice` into `EB.periodLattice`. Then there is a homomorphism `g : A ⟶ B`
with `complexPointMap g (EA.exp x) = EB.exp (f x)` for all `x`.
[Statement](ComplexHomAlgebraicityStatement.md)

The proof does not use Chow's theorem or a GAGA comparison. It replaces them with
a dimension count of Siegel type, carried out in a projective embedding of `A × B`.

## Helper results

The helpers are in the namespace `Langlands.AbelianScheme.ComplexHomAlgebraicity`.

- Complex points and homomorphisms. `pointEval p` is evaluation at a complex point
  `p`, an additive map on `A ⟶ B` (from `GroupScheme.evalHom`). Hence
  `complexPointMap_add`, `complexPointMap_zero` and `complexPointMap_nsmul`.
  `complexPointMap_id` and `complexPointMap_comp` express functoriality.
- The product. `inl`, `inr`, `fst` and `snd` are the inclusions and projections of
  `AbelianScheme.prod A B`, taken from `CommGroupScheme.prodInl`, `prodInr`, `prodFst` and
  `prodSnd` (module `Langlands.GroupScheme.Torus.InducedProducts`), with the four
  composition identities `inl_fst`, `inl_snd`, `inr_fst` and `inr_snd`.
- `linearMap_eq_zero_of_countable`: a `ℂ`-linear map with countable range is zero,
  since a nonzero value `T v` would give the injection `z ↦ z • T v` of `ℂ` into the
  range.
- `exists_compact_of_periodic`: if `σ` on `Fin EA.dimension → ℂ` is invariant under
  translation by `EA.periodLattice`, then there is a compact `K` with
  `∀ z, ∃ z' ∈ K, σ z' = σ z`. Here `K` is the fundamental parallelepiped of a `ℤ`-basis
  of the lattice; the argument is the one of Mathlib's
  `IsZLattice.isCompact_range_of_periodic`.
- `system`: a complex exponential system chosen from `complexExponentialStatement`
  (module `Langlands.AbelianScheme.ComplexExponentialProof`).
  `exp_coordinateDifferential` is its naturality: the exponential of `B` applied to
  `system.coordinateDifferential g x` is `complexPointMap g` of the exponential of `A`
  at `x`.
- `comparison E`: the `ℂ`-linear map `(system.obj A).liftLinear` (module
  `Langlands.AbelianScheme.ComplexUniformizationComparison`) applied to `E.exp`, with
  `exp_comparison : (system.obj A).exp (comparison E x) = E.exp x`. It relates an
  arbitrary exponential to the chosen one.
- The graph. `graphLinear EA EB f` is the `ℂ`-linear map
  `x ↦ D inl (comparison EA x) + D inr (comparison EB (f x))` into the covering space of
  the chosen exponential of `A × B`, with `D = system.coordinateDifferential`. The map
  `graph EA EB f` is this map followed by that exponential. By naturality,
  `graph_apply` gives
  `graph EA EB f x = complexPointMap inl (EA.exp x) + complexPointMap inr (EB.exp (f x))`.
  So `fst_graph` and `snd_graph` give the projections `EA.exp x` and `EB.exp (f x)`.
  The graph is continuous (`continuous_graph`). Since `f` preserves periods, it is
  invariant under `EA.periodLattice` (`graph_periodic`). `graphLinear_injective`: if
  `graphLinear` kills `v`, then `EA.exp (t • v) = 0` for every real `t` (apply `fst`).
  So the real line through `v` lies in the discrete lattice `EA.periodLattice`, and
  `v = 0` (`eq_zero_of_forall_real_smul_mem`).
- `exists_closure_dimension_le` (**dimension bound**): if `f` preserves periods, there
  are an abelian scheme `H` and `J : H ⟶ A × B` through which every `graph EA EB f x`
  factors, with `(system.obj H).dimension ≤ EA.dimension`.
- `forall_exists_graph` (**the closure is the graph**): if the graph factors through
  `J : H ⟶ A × B` and `(system.obj H).dimension ≤ EA.dimension`, then every complex point
  of `H` maps under `J` to a point of the graph.

## Proofs

`exists_closure_dimension_le`. `ComplexPointClosure.exists_closure`, applied to the
continuous additive map `graph EA EB f`, gives `H` and a closed immersion `J`. Every point
of the graph lifts to `H`, and every point of `H` lies in the Zariski closure of the
graph. `algebraicallyClosedProjectivity` gives a closed immersion
`e : (A × B).X.left ⟶ ProjectiveSpace ℂ N` over `Spec ℂ`. Let `Φ` be the ratio system
`ComplexProjectiveRatios.ratioSystem e he` on the complex points of `A × B`. The bound
is `ProjectiveRatioSystem.le_of_vanishing_le` (module
`Langlands.Analysis.SeveralComplex.ProjectiveRatioDimension`) applied to two maps:

- `σ = graph EA EB f` on `Fin EA.dimension → ℂ`, the upper-bound side. The preimages
  of the charts are open (`isOpen_chart`). The ratios along `σ` are analytic, because
  `analyticAt_ratio_exp` for the chosen exponential of `A × B` composes with the linear
  map `graphLinear`. Every value of `σ` is taken on the compact set `K` from
  `exists_compact_of_periodic`.
- `τ = fun w => complexPointMap J ((system.obj H).exp w)` on
  `Fin (system.obj H).dimension → ℂ`, the lower-bound side, at the point `0`. Choose a
  chart `j₀` containing `τ 0`. By `ratio_complexPointMap` and `mem_chart_complexPointMap`
  (module `Langlands.AbelianScheme.ComplexRatioTangent`), the ratio coordinates of `τ`
  for `e` are those of the exponential of `H` for the closed immersion `hom J ≫ e`.
  `eventually_exp_mem_chart` and `analyticAt_ratio_exp` give the chart and analyticity
  conditions near `0`. `eq_zero_of_fderiv_ratio_exp` shows that the differentials at `0`
  have no common nonzero kernel vector.

The remaining hypothesis says that a homogeneous polynomial vanishing on the range of
`σ` vanishes on the range of `τ`. It holds by
`ComplexProjectiveRatios.mem_vanishing_of_mem_closure`, since every point `τ w` lies in
the Zariski closure of the graph. So the dimension of `H` is at most that of `A`.

`forall_exists_graph`. Let `E` be the chosen exponential of `A × B`, `M = graphLinear EA
EB f` and `D = system.coordinateDifferential J`. By naturality,
`complexPointMap J ((system.obj H).exp w) = E.exp (D w)`. First, the range of `M` lies
in the range of `D`. For each `x` the graph point lifts to `H`, and the lift has the
form `(system.obj H).exp w`. Then `M x - D w` lies in the period lattice of `E`. So the
composite of `M` with the quotient map by `range D` takes values in the image of this
lattice, a countable set. By `linearMap_eq_zero_of_countable` the composite is zero.
Second, `M` is injective, so its range has dimension `EA.dimension`. The range of `D`
has dimension at most `(system.obj H).dimension ≤ EA.dimension`. Hence the two ranges
are equal. Every complex point of `H` has the form `(system.obj H).exp w`
(surjectivity of the exponential), and `D w = M x` for some `x`. Its image under `J` is
therefore `E.exp (M x) = graph EA EB f x`.

`complexHomAlgebraicity`. Take `H` and `J` from `exists_closure_dimension_le` and put
`π = J ≫ fst : H ⟶ A`. Every complex point of `A` is some `EA.exp x`, and the lift of
`graph EA EB f x` to `H` maps to it by `fst_graph`. So `π` is surjective on complex
points, and by `ComplexPointClosure.surjective_of_complexPointMap` it is surjective.
`surjectiveHomQuasiSection` (module
`Langlands.AbelianScheme.SurjectiveHomQuasiSectionProof`) gives `σ : A ⟶ H` and
`n > 0` with `σ ≫ π = n • 𝟙 A`. Let `g' = σ ≫ J ≫ snd : A ⟶ B`.

- `g'` induces `n • f`. By `forall_exists_graph`, `J` maps `σ (EA.exp x)` to some graph
  point `graph EA EB f y`. Applying `fst` shows `EA.exp y = EA.exp (n • x)`. So
  `y - n • x` is a period, and `f (y - n • x)` is a period of `EB`. Applying `snd` then
  gives `complexPointMap g' (EA.exp x) = EB.exp (n • f x)`.
- `g'` kills the `n`-torsion of `A`. By `periodTorsionMap_surjective` (module
  `Langlands.AbelianScheme.ComplexPeriodTorsion`), every geometric `n`-torsion point of
  `A` is `EA.exp (n⁻¹ • v)` for a period `v`. Its image under `g'` is `EB.exp (f v) = 0`.
  Through `GroupScheme.Tate.toSection_injective` this shows that `homTorsionRestriction` sends `g'`
  to `0`.
- `homTorsionRestriction_ker` (module `Langlands.AbelianScheme.HomTorsionRestriction`;
  `ℂ` is algebraically closed of characteristic `0`) identifies this kernel with
  `n • Hom(A, B)`. So `g' = n • g` for a homomorphism `g : A ⟶ B`.

Finally, write `EA.exp x = n • EA.exp (n⁻¹ • x)`. Then
`complexPointMap g (EA.exp x) = complexPointMap g' (EA.exp (n⁻¹ • x)) = EB.exp (f x)`.

The theorem depends on the axioms `propext`, `Classical.choice` and `Quot.sound` only.

## Relation to the sources

J. S. Milne, *Introduction to Shimura Varieties*, in J. Arthur, D. Ellwood and
R. Kottwitz (eds.), *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay
Mathematics Proceedings 4 (2005); literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`. Printed page `p` is PDF page
`p + 12`.

- Proposition 6.5, printed p. 318 (PDF p. 330): `f` defines a holomorphic homomorphism
  of complex tori.
- Theorem 3.11 (Chow), printed p. 291 (PDF p. 303), and the remark after Theorem 6.7,
  printed p. 319 (PDF p. 331): holomorphic maps of abelian varieties are regular.
- Aside 6.6, printed p. 318 (PDF p. 330): a regular map of abelian varieties sending
  `0` to `0` is a homomorphism.

Milne's route makes the holomorphic map regular by Chow's theorem. This proof does not
use Chow's theorem. It shows that the Zariski closure of the graph of `f` in `A × B`
has the expected dimension, by the counting argument of Siegel's theorem on the
transcendence degree of meromorphic function fields. Schwarz's lemma of high order on
a compact fundamental domain gives the upper bound, and the immersed exponential of
the closure gives the lower bound. A countability argument then shows that the
closure is the graph. Its first projection onto `A` is surjective, and the
homomorphism is obtained from a quasi-section of this projection, which inverts it up
to multiplication by `n`, by dividing by `n`. Aside 6.6 is not needed, because the construction produces a
homomorphism directly. The intermediate statements are internal to the Library.
