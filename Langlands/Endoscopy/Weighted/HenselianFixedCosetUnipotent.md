# Fixed cosets over strictly Henselian rings: the unipotent case

The module `Langlands.Endoscopy.Weighted.HenselianFixedCosetUnipotent` proves
`henselianFixedCosetUnipotent : HenselianFixedCosetUnipotentStatement`, the unipotent case of the
fixed-coset assertion of Waldspurger's Lemma 5.7(i) over a strictly Henselian ring (statement in
[`HenselianFixedCoset`](HenselianFixedCoset.md)). It adds four auxiliary theorems, no definitions
and no axioms.

## Statement proved

Let `R` be a Noetherian Henselian valuation domain with separably closed residue field and
fraction field `K` of characteristic zero, `G` a connected reductive group over `K` with a
reductive integral model `M` over `R`, `α` an automorphism of `G` with `α^m = 1`, `m > 0`
invertible in `R`, that extends to an automorphism of `M`, and `i : D ⟶ G` a neutral fixed
group of `α` (`IsConnectedFixed α i`). Let `χ` be a cocharacter of `M` whose generic fibre `λ`
is fixed by `α`. If `u ∈ U_G(λ)(K)` and `u⁻¹ α(u) ∈ M(R)`, then there is `d ∈ D(K)` with
`i(d)⁻¹ u ∈ M(R)`.

## Auxiliary theorems

In the namespace `Langlands.GroupScheme.IntegralModel`, for an integral model `M` of `G` and a
cocharacter `χ` of `M` with generic fibre `λ = χ_K ≫ M.genericIso.hom`:

- `integralPointMap_mem_unipotent`: an integral point of `U_M(χ)` is, as a point of `G(K)`, a
  point of `U_G(λ)`. The base change of `U_M(χ)` to `K` is `U_{M_K}(χ_K)`
  (`Dynamic.unipotent_baseChange`), and the isomorphism `M_K ≅ G` carries it into `U_G(λ)`
  (`Dynamic.unipotent_le_comap`).
- `mem_unipotent_of_integralPointMap`: conversely, an integral point whose generic point lies in
  `U_G(λ)` lies in `U_M(χ)`. The orbit map `t ↦ χ(t) x χ(t)⁻¹` of the integral point `x` is a
  morphism `𝔾_{m,R} ⟶ M`; over `K` it extends to `𝔸¹_K`, and
  `AffineLine.exists_extension_of_injective` (module
  [`IntegralLimit`](../../GroupScheme/Dynamic/IntegralLimit.md)) extends it over `𝔸¹_R`. The value
  at `0` of the extension is an integral point whose generic point is the limit `1`, so it is
  `1` because the generic point map is injective.
- `comp_hom_eq_of_generic`: if `λ ∘ α = λ` and `f : M ⟶ M` extends `α`, then `χ ≫ f = χ`. Both
  sides agree after base change to `K`; `𝔾_{m,R}` is flat over `R` and the model is separated, so
  two morphisms out of it that agree generically are equal (`hom_ext_of_genericPoints`).

In the namespace `Langlands.Endoscopy.Weighted`:

- `IsConnectedFixed.exists_eq_of_mem_unipotent`: for `G` affine and locally of finite type over a
  field `K` of characteristic zero, `λ` fixed by `α` and `w ∈ U_G(λ)(K)` fixed by `α`, there is
  `d ∈ D(K)` with `i(d) = w`. The orbit map of `w` extends to `e : 𝔸¹_K ⟶ G` with `e(0) = 1` and
  `e(1) = w`. Since `λ` and `w` are fixed by `α`, `e ≫ α` is again an extension of the orbit map
  of `w`, so `e ≫ α = e` by uniqueness of extensions (`IsOrbitExtension.unique`). The affine line
  is connected, so `IsConnectedFixed.exists_eq_of_connected` (module
  [`FixedNeutralPoints`](FixedNeutralPoints.md)) applied at the rational point `1` gives `d`.

## Proof of the main theorem

Write `σ = α` acting on `G(K)`; then `σ^m = id` because `α^m = 1`.

1. The cocycle `a = u⁻¹ σ(u)` lies in `U_G(λ)(K)`, because `U_G(λ)` is `σ`-stable (`λ` is
   fixed by `α`). By hypothesis `a` is the generic point of an integral point `a_R ∈ M(R)`, and
   `mem_unipotent_of_integralPointMap` puts `a_R` in `U_M(χ)(R)`.
2. Since `M` is affine, `AffineCoordinates.groupSchemeIso` identifies `M` with a corepresented
   group scheme on its coordinate ring; that ring is of finite type over `R` because `M` is
   smooth (`AffineCoordinates.algebraFiniteType`). Transport `f` to an endomorphism `φ` and `χ`
   to a cocharacter `χ'` of the corepresented group; `χ' ≫ φ = χ'` by `comp_hom_eq_of_generic`.
   The map `pt` from the corepresented group's `R`-points to `G(K)` (through `M(R)`) is an
   injective homomorphism intertwining `φ` with `σ`; hence `φ^m = id` on `R`-points.
3. The transported cocycle `a'` satisfies `partialProd φ a' m = 1`: under `pt` it becomes
   `partialProd σ (u⁻¹ σ(u)) m = u⁻¹ σ^m(u) = 1` (`map_partialProd` and
   `partialProd_inv_mul_map`, module
   [`FilteredCyclicCocycle`](../../GroupTheory/FilteredCyclicCocycle.md)).
4. `Corepresented.IntegralWeightFiltration.exists_eq_inv_mul_comp` (module
   [`IntegralWeightFiltration`](../../GroupScheme/Dynamic/IntegralWeightFiltration.md)), which
   uses that `m` is invertible in `R`, gives `b'` in `U(χ')(R)` with `a' = b'⁻¹ φ(b')`. Its image
   `b = pt(b')` is the generic point of an integral point of `U_M(χ)`, so it lies in `U_G(λ)(K)`
   by `integralPointMap_mem_unipotent`, and `u⁻¹ σ(u) = b⁻¹ σ(b)`.
5. Then `w = u b⁻¹` lies in `U_G(λ)(K)` and `σ(w) = w`. By
   `IsConnectedFixed.exists_eq_of_mem_unipotent` there is `d ∈ D(K)` with `i(d) = w`, and
   `i(d)⁻¹ u = b` is the generic point of the integral point `b'` transported back to `M(R)`.
