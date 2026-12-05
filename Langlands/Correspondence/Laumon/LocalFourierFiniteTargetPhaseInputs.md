# The inputs of the phase at infinity of the transform at the origin

Module: `Langlands.Correspondence.Laumon.LocalFourierFiniteTargetPhaseInputs`.

This file states three inputs and one reduction for
`LocalFourierFiniteTargetPhaseLiftStatement` (module `LocalFourierFiniteTargetPhaseLift`). It
proves nothing. All statements are `Prop`-valued definitions in the namespace
`Langlands.Henniart.Laumon`.

## The argument

Let `k` be a finite field, `ℓ ≠ char k` a prime, `ψ ≠ 1` a nontrivial additive character of
`k` (the hypothesis of the target statement) and `K` a perverse complex on the affine line `A`, with transform `K' = 𝓕ψ(K)` on the dual line `A'`
(both are the Library line `fourierLine k`). Assume that the stalk of `K'` at the origin `0'`
vanishes. Laumon (1987), (2.3.2) and Proposition (2.3.2.1) (iii), printed pp. 159–160, and
Lemme (2.4.2.1) (ii), printed p. 162, give the chain of identifications of representations of
the arithmetic Galois group of the punctured trait `η₀` at `0'`:

1. `(𝓗⁻¹ K')|η₀`, as a representation, is degree `-1` of the stalk at the geometric special
   point `s̄` of the nearby cycles `Ψ(K'|S₀)` on the henselian trait `S₀` of `A'` at `0'`:
   for a complex on a henselian trait the nearby cycles at `s̄` are its geometric generic stalk
   (SGA 7 XIII (2.1.4)), and pullback to a point is exact.
2. The specialization triangle `Li^* ⟶ Ψ ⟶ Φ` of `K'|S₀` (SGA 7 XIII (1.4.2.2)) has first
   vertex at `s̄` the stalk of `K'` at a geometric point over `0'`, which vanishes. So the map
   `Ψ ⟶ Φ` is invertible at `s̄`, and `R⁻¹Φ_{η̄}(K')` is `(𝓗⁻¹ K')|η₀`.
3. `FourierFiniteVanishingCyclesStatement` (module `FourierFiniteCycles`), at the target point
   `0'`, identifies `RΦ_{η̄}(K')` with the stalk at `(∞, s̄)` of the vanishing cycles of the
   shifted extended kernel `B_K[1]` on the strict finite chart, equivariantly and naturally
   in `K`. This is Proposition (2.3.2.1) (iii), which rests on the exchange of vanishing
   cycles with proper direct image (SGA 7 XIII (2.1.7.1), printed p. 101).
4. Lemme (2.4.2.1) (ii): for `K|η_∞ ≅ V[1]`, degree `-1` of that stalk is the local Fourier
   transform `F^(∞,0')(V)`. For perverse `K` the restriction `K|η_∞` is `(𝓗⁻¹ K)|η_∞` placed
   in degree `-1`, so `V = (𝓗⁻¹ K)|η_∞`.

The target asks for these identifications for a functor `K` from a category `C`, naturally in
the object of `C`. The three inputs below are the forms of steps 1 and 4 that this needs. Step 2
uses only the specialization triangle and the given systems of vanishing-cycles maps.

## Notation

- `finiteTargetNearbyStalkMap ℓ g`: for `g : M ⟶ M'` of bounded constructible complexes on the
  line, the map of stalk coefficient complexes at `s̄` of the nearby cycles `Ψ(M|S₀)` on the
  identity chart of the trait `S₀` at the origin (`finiteFourierTargetTrait k k 0`), induced by
  `g` through the nearby-cycles functor of the trait. Its degree-`n` cohomology is a map
  `finiteTargetNearbyStalkCohomology ℓ 0 M n ⟶ finiteTargetNearbyStalkCohomology ℓ 0 M' n`.
- `finiteFourierOriginChartStalkMap ℓ ψ S g`: for `g : K ⟶ K'` and a system `S` of
  vanishing-cycles maps on the strict finite chart at the origin, the map of stalk coefficient
  complexes at `(∞, s̄)` (`finiteFourierInfinityStrictPoint k 0`) of the vanishing cycles
  `finiteFourierChartVanishingCycles ℓ ψ 0 K ⟶ finiteFourierChartVanishingCycles ℓ ψ 0 K'`
  induced by the map of chart kernels `finiteFourierChartKernelMap ℓ ψ 0 g` and `S.map`. It is
  the map that appears in the naturality clause of `IsFiniteFourierStalkComparison` at `κ = k`,
  `a = 0`.

## `FiniteTargetOriginMonodromyStatement`

For every finite field `k`, prime `ℓ ≠ char k` and integer `n` there is a family of
`ℚ̄_ℓ`-linear isomorphisms `θ M`, one for each bounded constructible complex `M` on the line,

`θ M : fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) ((𝓗ⁿ M)|η₀) ≃
  finiteTargetNearbyStalkCohomology ℓ 0 M n`

(the right side read as a `ℚ̄_ℓ`-module through `localFourierStalkScalars`), such that

- each `θ M` is an identification (`IsLocalFourierStalkIdentification`) of the monodromy
  representation with the action, in degree `n`, of the arithmetic Galois group on the stalk at
  `s̄` of the nearby cycles, given by `rationalPointStalkAction` with the nearby-cycles action
  `nearbyCyclesAction` on the identity chart of `S₀` and the rational point
  `Spec (endResidue k)`;
- the family is natural in `M`: for `g : M ⟶ M'` and `x` in the stalk of `(𝓗ⁿ M)|η₀`,
  `θ M' ((𝓗ⁿ g)|η₀ x)` is the image of `θ M x` under degree `n` of
  `finiteTargetNearbyStalkMap ℓ g`.

Here `(𝓗ⁿ M)|η₀` is `(lineEndCohomologyFunctor k ℓ .zero n).obj M`, the pullback of the
cohomology sheaf `𝓗ⁿ M` along `puncturedEndToLine k .zero`, and `(𝓗ⁿ g)|η₀ x` is
`lisseStalkMap` of its map.

This is the origin form of `InfiniteFourierTargetMonodromyStatement` (module
`LocalFourierGlobalMonodromyInputs`), which states the same identification for the transform at
`∞'`, with the same conventions for the action. The present statement holds for every complex
`M`, not only for transforms, and it adds naturality in `M`. Source: SGA 7 XIII (2.1.4)
(nearby cycles of a complex on a henselian trait), and Laumon (1987), (2.3.2), printed p. 159,
where `R⁻¹Ψ_{η̄}(K')` is identified with the generic geometric stalk.

## `LocalFourierInfinityZeroNaturalStalkStatement`

For every finite field `k`, prime `ℓ ≠ char k`, character `ψ`, system `S` of vanishing-cycles
maps on the strict finite chart at the origin (the chart of
`FourierFiniteVanishingCyclesStatement` at `κ = k`, `a = 0`) with `S.IsSystem`, and local
system `T : LocalFourierSystem k`, there is a family of isomorphisms `d K V e`, one for each
complex `K` on the source line, lisse sheaf `V` on the punctured trait `η_∞` and representative
`e : LocalFourierRepresentative ℓ K V .infinityZero` (an isomorphism
`L(q)^* K ≅ V[1]` with `q = puncturedEndToLine k .infinity`),

`d K V e : H⁻¹(stalk at (∞, s̄) of finiteFourierChartVanishingCycles ℓ ψ 0 K) ≅
  localFourierInfinityZero ℓ ψ V`,

such that

- each `d K V e` intertwines, in degree `-1`, the arithmetic action on the stalk at `(∞, s̄)`
  given by `rationalPointStalkAction` with `S.act` at the rational point
  `finiteFourierInfinityPoint k 0`, with the action `localFourierInfinityZeroAction ℓ ψ T V` of
  `F^(∞,0')(V)`;
- the family is natural: for `g : K ⟶ K'` and `h : V ⟶ V'` with
  `L(q)^* g ≫ e' = e ≫ h[1]` (where `h` acts through `localFourierLisseInputMap`), degree `-1`
  of `finiteFourierOriginChartStalkMap ℓ ψ S g` followed by `d K' V' e'` equals `d K V e`
  followed by `localFourierStalkMap ℓ ψ .infinityZero T h`.

Source: Laumon (1987), Lemme (2.4.2.1) (ii), printed p. 162, for the identification of the
stalk at `(∞, 0')` of the vanishing cycles of the global kernel with the local Fourier
transform, combined with the functoriality and the Galois equivariance of the vanishing cycles
under the map of charts. The pullback comparison of vanishing cycles along a smooth map is
SGA 7 XIII (2.1.7.2), printed p. 101; its form for the weakly étale map to the henselian chart
is the Library's `nonempty_vanishingCyclesPullbackIso` (module `VanishingCyclesComparisons`).
The chart at `(∞, 0')` of the
global kernel used by the Library's `LocalFourierPhase.globalChart k .infinityZero` and
`localFourierGlobalVanishingCycles ℓ ψ .infinityZero K` is, by definition, the strict finite
chart at the origin with the chart kernel `finiteFourierChartKernel ℓ ψ 0 K`; the closed point
`localFourierGlobalStrictPoint k .infinityZero` is `finiteFourierInfinityStrictPoint k 0`
(`localFourierGlobalStrictPoint_infinityZero`). The isomorphism itself, without the action and
naturality, is what the proof of `localFourierInfinityZeroStalkComparison` constructs for
`K = j_!F[1]`.

The statement is quantified over all systems `S` and `T` rather than asserting that some exist.
Both actions and both maps are determined by the systems' defining properties at these stalks.
The stalk at `(∞, s̄)` of the restriction of `B_K[1]` to the special fibre vanishes, because
`B_K` is extended by zero from `A × A'`. So the second arrow `Ψ ⟶ Φ` of the specialization
triangle is invertible there, and the third components that `S.IsSystem` requires are
determined at that stalk by the nearby-cycles maps. The module `LocalFourierStalkCanonicity`
proves the general determination lemmas (`map_triangleHom₃_eq_of_isIso`,
`VanishingCyclesMaps.map_map_eq_of_isFunctorial`, `VanishingCyclesMaps.map_act_eq_of_isZero`). On the local side, `localFourierStalkAction_eq_of_systems` and
`localFourierStalkMap_eq_of_systems` show that the action and the maps of `F^(∞,0')` do not
depend on the local system.

## `CurvePerverseInfinityRepresentativeStatement`

For every finite field `k`, prime `ℓ ≠ char k`, category `C` (universes `v`, `w`) and functor
`K : C ⥤ Dᵇc(A)` all of whose values have perverse Weil realization, there is a natural
isomorphism

`K ⋙ ι ⋙ L(q)^* ≅ K ⋙ lineEndCohomologyFunctor k ℓ .dualInfinity (-1) ⋙ lisseComplexFunctor ⋙ ι ⋙ [1]`

of functors to complexes on the punctured trait at infinity, where `q` is
`puncturedEndToLine k .infinity` and `ι` forgets bounded constructibility. Its component at `X`
is a representative `LocalFourierRepresentative ℓ (K X) ((𝓗⁻¹ K X)|η_∞) .infinityZero`.

Source: a perverse complex on a smooth curve is, on its lisse locus, a lisse sheaf placed in
degree `-1` (Beilinson–Bernstein–Deligne 1982, (4.0.1)–(4.0.2), printed p. 102). The punctured
trait maps to the generic point, so `K|η_∞` has cohomology only in degree `-1`
(`isZero_homology_genericPullback_of_isCurvePerverse`, module `FourierGenericConcentration`),
and a complex with a single cohomology object is naturally that object shifted. Laumon (1987)
uses this normalization in (2.4.2), printed p. 162, and in the proof of (2.3.2.1).

The two ends `.infinity` and `.dualInfinity` give the same map `puncturedEndToLine`; the
statement uses `.dualInfinity` for the cohomology functor because the target statement takes its
inputs in `LocalFourierEndLisse k ℓ .dualInfinity`.

## `LocalFourierFiniteTargetPhaseReductionStatement`

`FourierFiniteVanishingCyclesStatement → FiniteTargetOriginMonodromyStatement →
LocalFourierInfinityZeroNaturalStalkStatement → CurvePerverseInfinityRepresentativeStatement →
LocalFourierFiniteTargetPhaseLiftStatement`, in universes `u`, `v`, `w`.

The intended proof composes steps 1 to 4 above for `K' = 𝓕ψ(K X)`: the isomorphism of the first
input; the second arrow of the specialization triangle at `s̄`, invertible by the vanishing of
the origin stalk, with the actions and maps matched by the system of
`FourierFiniteVanishingCyclesStatement` on the identity chart of the trait; the stalk comparison
of `FourierFiniteVanishingCyclesStatement` at `κ = k`, `a = 0`, and the second input applied to
the system of that statement on the finite chart, the given local system and the
representatives of the third input. The naturality of the lift follows from the naturality
clauses of the four steps.

## References

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), (2.3.2), Proposition (2.3.2.1), printed pp. 159–160;
  (2.4.2) and Lemme (2.4.2.1), printed p. 162.
- P. Deligne, *Le formalisme des cycles évanescents*, in *Groupes de monodromie en géométrie
  algébrique (SGA 7 II)*, LNM 340 (1973), Exposé XIII: (1.4.2.2), printed pp. 97–98; (2.1.4),
  printed p. 100; (2.1.7.1) (proper direct image) and (2.1.7.2) (smooth pullback), printed
  p. 101.
- A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
  (4.0.1)–(4.0.2), printed p. 102.
