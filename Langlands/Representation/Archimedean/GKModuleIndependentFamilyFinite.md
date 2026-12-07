# Independent families in an admissible `(𝔤, K)`-module with an infinitesimal character

Lean module: `Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite`.

The module proves, for an abstract Harish-Chandra pair `P : HarishChandraPair K L`, that an
independent family of nonzero `(𝔤, K)`-submodules of an admissible space with a fixed
infinitesimal character is finite, provided Harish-Chandra's finiteness of irreducible admissible
modules with that infinitesimal character is given as a hypothesis. It is the argument behind
Borel–Wallach, *Continuous cohomology, discrete subgroups, and representations of reductive
groups* (2nd ed., 2000), I.5.5 (printed p. 18): finitely generated admissible modules with an
infinitesimal character have finite length, because they have irreducible subquotients of
finitely many isomorphism types. Everything here is proved; nothing is assumed beyond the
hypotheses of each theorem.

## Results

All declarations are in the namespace `Langlands.Archimedean`.

- `quotientLieAction π S hS`: for a Lie algebra action `π : L →ₗ⁅ℂ⁆ Module.End ℂ M` and an
  `L`-stable subspace `S`, the induced action on `M ⧸ S`
  (`quotientLieAction_mk`: it sends the class of `x` to the class of `π X x`).
- `lift_apply_of_intertwines`: a linear map `f : M → M'` with `f (π X x) = π' X (f x)` for all
  `X` intertwines the actions `UniversalEnvelopingAlgebra.lift ℂ π u` and
  `UniversalEnvelopingAlgebra.lift ℂ π' u` of every `u ∈ U(L)`.
- `isGKModule_quotient`: if `P.IsGKModule κ π` and `S` is stable under `K` and `L`, then the
  quotient `M ⧸ S`, with `κ.quotient S` and `quotientLieAction π S`, is again a
  `(𝔤, K)`-module in the sense of `HarishChandraPair.IsGKModule`.
- `exists_lift_intertwiner_of_compact_mul_scalar`: let `κ` be a representation of `K` on `N`
  whose vectors lie in finite-dimensional stable subspaces and whose matrix coefficients
  `k ↦ μ (κ k x)` are continuous, let `ι : K₀ →* K` be a continuous homomorphism from a compact
  group, and assume every `κ k` equals `a • κ (ι k₀)` for some `k₀ ∈ K₀` and `a ∈ ℂ`. If
  `q : N → N''` is a `K`-equivariant surjection, every `K`-intertwiner `ψ` from a matrix
  representation `τ` of `K` into `N''` lifts to a `K`-intertwiner `ψ'` into `N` with
  `q ∘ ψ' = ψ`.
- `exists_isIrreducibleGKModule_quotient`: a nonzero vector `v` of a subspace `M'` stable under
  `K` and `𝔤` lies in a stable subspace `N ≤ M'` having a stable subspace `S` such that the
  quotient `N ⧸ S` is irreducible (`IsIrreducibleGKModule`).
- `finite_of_iSupIndep_of_isAdmissible`, the main theorem, described below.

## The main theorem

Let `ρ` and `π` be actions of `K` and `L` on `V`, `W ≤ V` a subspace and
`c : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) → ℂ`. The hypotheses are:

- `hGK`: every subspace `N` stable under `ρ` and `π` (`PlaceComponent.IsStable`) is a
  `(𝔤, K)`-module with the restricted actions;
- `hadm`: `W` is admissible, `PlaceComponent.IsAdmissible ρ W`: for every continuous
  `τ : K →* Matrix (Fin d) (Fin d) ℂ` the space of `K`-intertwiners from `τ` into `V` with
  values in `W` is finite-dimensional;
- `hsplit`: there are a compact topological group `K₀` and a continuous `ι₀ : K₀ →* K` such
  that every `k ∈ K` acts on `W` as `a • ρ (ι₀ k₀)` for some `k₀ ∈ K₀` and `a ∈ ℂ`;
- `hB`: there are finitely many `(𝔤, K)`-modules `U j` (`j : Fin m`), irreducible and
  admissible, such that every irreducible admissible `(𝔤, K)`-module, in the universe of `V`,
  on which each central `z` acts by `c z • 1` is isomorphic to some `U j` compatibly with `K`
  and `L`. This is the form of Harish-Chandra's finiteness theorem (Wallach, *Real reductive
  groups I*, 1988, Theorem 5.5.6) used for the Harris pair in
  `Langlands.Shimura.KottwitzReal.HarrisGKFinitenessStatement`.

The conclusion: if `M : ι → Submodule ℂ V` is independent (`iSupIndep M`), each `M i` is
nonzero, contained in `W`, stable under `ρ` and `π`, and every central `z` acts on `M i` by
`c z`, then `Finite ι`.

## Implemented proof

**Quotients.** `quotientLieAction` is `Submodule.mapQ` applied to each `π X`.
`lift_apply_of_intertwines` writes `u` as the image of a tensor `t` under
`UniversalEnvelopingAlgebra.mkAlgHom` and inducts on `t` (`TensorAlgebra.induction`): scalars,
generators `ι X` (where the claim is the hypothesis), sums and products. `isGKModule_quotient`
checks the four conditions of `IsGKModule` on classes of vectors: finite-dimensional spans of `K`-orbits and
continuity of matrix coefficients pass to images under the quotient map, and so do the
derivative and covariance conditions.

**Lifting intertwiners.** The range `T` of `ψ` is finite-dimensional and `K`-stable; a basis
of `T` turns it into a matrix representation `τ'`
(`GKModuleDensity.matrixRep`). Maschke's theorem for the compact group `K₀`
(`CompactMaschke.exists_lift_intertwiner`, applied to `κ ∘ ι` and `κ'' ∘ ι`) gives a
`K₀`-intertwiner `s` from `τ'` into `N` with `q ∘ s` the inclusion of `T`. Since
`κ k = a • κ (ι k₀)` on `N` and `q` is surjective and equivariant, also
`κ'' k = a • κ'' (ι k₀)` on `N''`, hence `τ' k = a • τ' (ι k₀)`, and `s` intertwines all of `K`.
Composing `s` with the coordinates of `ψ` gives `ψ'`.

**An irreducible quotient.** `N` is the intersection of all stable subspaces containing `v`.
Among the stable subspaces of `N` not containing `v`, Zorn's lemma (`zorn_le_nonempty₀`, with
directed suprema computed by `Submodule.mem_sSup_of_directed`) gives a maximal one, `S`. A
stable subspace of `N ⧸ S` pulls back to a stable subspace of `N` containing `S`: either it
contains `v`, and then it is all of `N` by minimality of `N`, or it equals `S` by maximality.
So `N ⧸ S` is irreducible; it is nonzero since `v ∉ S`.

**Main theorem.** For each `j` choose a nonzero `w ∈ U j`; its `K`-orbit span is
finite-dimensional (the `U j` are `(𝔤, K)`-modules), and a basis makes it a continuous matrix
representation `τ j` of dimension `d j`, with a nonzero intertwiner from `τ j` into `U j` (the
inclusion of the orbit span).

For each `i`, take a nonzero `v ∈ M i` and the irreducible quotient `Q = N ⧸ S` above, with
`N ≤ M i ≤ W`. `Q` is a `(𝔤, K)`-module by `hGK` and `isGKModule_quotient`. It is admissible:
every intertwiner into `Q` lifts to `N` by `exists_lift_intertwiner_of_compact_mul_scalar`
(the splitting `hsplit` holds on `N ⊆ W`), and the intertwiners into `N` embed into the
finite-dimensional intertwiners into `W`. Each central `z` acts on `Q` by `c z`, by
`lift_apply_of_intertwines` for the quotient map. So `hB` makes `Q` isomorphic to some
`U (j i)`; transporting `τ (j i) → U (j i)` to `Q` and lifting to `N` gives a nonzero
intertwiner `T i` from `τ (j i)` into `V` with values in `M i`.

If `ι` were infinite, one `j₀` would be `j i` for infinitely many `i`
(`Finite.exists_infinite_fiber`). The corresponding `T i` lie in the finite-dimensional
`PlaceComponent.intertwiners ρ W (d j₀) (τ j₀)`, and they are linearly independent: a vanishing
finite combination, evaluated at a vector where a given `T i` is nonzero, is a vanishing sum of
vectors of the independent `M i` (`iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero`), so each term
vanishes. An infinite linearly independent family in a finite-dimensional space contradicts
`LinearIndependent.finite`.
