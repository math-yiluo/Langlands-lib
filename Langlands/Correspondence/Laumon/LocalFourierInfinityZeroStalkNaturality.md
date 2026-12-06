# The stalk identification at `(∞, s̄)` for the phase `(∞,0')`

The module `Langlands.Correspondence.Laumon.LocalFourierInfinityZeroStalkNaturality`
constructs, for the phase `(∞,0')`, the identification

\[
  \mathcal H^{-1}\bigl(R\Phi(\bar B_K)\bigr)_{(\infty,\bar s)} \;\cong\; F^{(\infty,0')}(V)
\]

of the degree `−1` stalk at `(∞, s̄)` of the vanishing cycles of the shifted extended kernel of
`K` on the strict finite chart at the origin of the dual line with Laumon's local Fourier
transform of a lisse `V` on `η_∞`, for every representative
`e : L(q)^* K ≅ V[1]` (`LocalFourierRepresentative ℓ K V .infinityZero`). It shows that the
identification intertwines the arithmetic actions and that it is natural in `(K, V, e)`, given
the naturality square of the chart comparisons at the closed pair of the local chart. With that
square (module `LocalFourierChartComparisonNaturality`), the module
`LocalFourierInfinityZeroNaturalStalkProof` assembles these results into a proof of
`LocalFourierInfinityZeroNaturalStalkStatement` (module
`LocalFourierFiniteTargetPhaseInputs`): Laumon 1987, Lemme (2.4.2.1) (ii), printed p. 162,
read on stalks, with the functoriality of vanishing cycles and of their Galois actions of
SGA 7 XIII (2.1.1)–(2.1.2), printed pp. 98–100.

The identification itself is the Library's generic stalk comparison `stalkComparisonIso`
(module `LocalFourierStalkComparison`) for the chart comparison
`localFourierChartComparison` induced by the shifted source identification
`e.shiftedSourceIso`. What this module adds is the bookkeeping for `(∞,0')`: the closed pair of
the local chart lies over the point `(∞, s̄)` of the strict finite chart at the origin, the
global systems of vanishing-cycles maps may be exchanged at that point because the special
fibre of the global kernel vanishes there, and the comparison is natural in its inputs.

## Shift bookkeeping

- `shiftNegOneIso_naturality`: if isomorphisms `E : P ≅ Q⟦1⟧` and `E' : P' ≅ Q'⟦1⟧`
  intertwine `u : P ⟶ P'` with `m⟦1⟧`, then the induced isomorphisms `P⟦-1⟧ ≅ Q` and
  `P'⟦-1⟧ ≅ Q'` (shift by `-1`, then `shiftFunctorCompIsoId`) intertwine `u⟦-1⟧` with `m`.
- `functor_shiftOneIso_naturality`: for a functor `F` commuting with the shift, the
  isomorphisms `F e` followed by the shift compatibility of `F` intertwine `F u` with
  `(F m)⟦1⟧` when `e`, `e'` intertwine `u` with `m⟦1⟧`.

## Naturality of the generic stalk comparison

The variables are a morphism `g` of strict special fibres, complexes `C₁, C₁'` on the source
and `C₂, C₂'` on the target, comparisons `Θ : Lg^* C₂ ⟶ C₁⟦n⟧` and `Θ' : Lg^* C₂' ⟶ C₁'⟦n⟧`,
maps `u₁ : C₁ ⟶ C₁'`, `u₂ : C₂ ⟶ C₂'`, and points `x₁`, `x₂ = x₁ ≫ g`.

- `pointSectionsShiftIso_hom_naturality`: the shift compatibility of stalk coefficient
  complexes (`pointSectionsShiftIso`) is natural.
- `stalkComparisonMap_naturality`, `stalkComplexComparison_naturality`: if the square
  `Lg^*(u₂) ≫ Θ' = Θ ≫ u₁⟦n⟧` commutes after pullback to `x₁`, the maps `stalkComparisonMap`
  and `stalkComplexComparison` intertwine the stalk maps of `u₂` at `x₂` and of `u₁` at `x₁`.
- `stalkComparisonIso_hom_eq`: the forward map of `stalkComparisonIso` is cohomology of
  `stalkComplexComparison` followed by the shift isomorphism of cohomology (by definition).
- `stalkComparisonIso_naturality`: under the same hypothesis the isomorphisms
  `stalkComparisonIso` of `Θ` and `Θ'` (for invertible `Θ`, `Θ'`) form a commutative square
  with the degree-`a` cohomology of the stalk map of `u₂` and the degree-`b` cohomology of the
  stalk map of `u₁`, `n + a = b`.

## Systems of vanishing-cycles maps at a point

- `VanishingCyclesMaps.map_map_eq_of_isZero`: two functorial systems of vanishing-cycles maps
  have the same maps after pullback to a point `y` at which the special-fibre term
  `Li^* K` of the vanishing-cycles triangle of the source vanishes. At such a point the
  nearby-to-vanishing map becomes invertible, and the Library lemma
  `VanishingCyclesMaps.map_map_eq_of_isFunctorial` applies.
- `VanishingCyclesMaps.map_map_eq_of_isZero_of_eq`: the same at a point `y₁` equal to a point
  `y₀` at which the vanishing holds.

## Invertibility and actions for an arbitrary phase

- `isIso_localFourierStrictKernelIso`, `isIso_localFourierChartComparison_of_exchange`: the kernel
  identification and the chart comparison induced by an invertible `d`, an exchange with
  invertible third component and an invertible shift comparison are invertible.
- `rationalPointStalkAction_eq_of_isVanishingCyclesAction_of_eq`: two compatible actions induce
  the same action on the stalk at a rational point equal to a rational point at which the
  special fibre of the kernel vanishes (from `rationalPointStalkAction_eq_of_isVanishingCyclesAction`).

## The phase `(∞,0')`

- `localFourierStrictPoint_comp_infinityZero`: the closed pair `x` of the local chart maps to
  the point `(∞, s̄)` (`finiteFourierInfinityStrictPoint k 0`) of the strict finite chart at the
  origin (from `localFourierStrictPoint_comp` and `localFourierGlobalStrictPoint_infinityZero`).
- `localFourierInfinityZeroChartStalkIso`: for an invertible comparison
  `Θ : Lg^* Φ_glob ≅ Φ(B)⟦2⟧` on the `(∞,0')` chart, the isomorphism `stalkComparisonIso` from
  the degree-`−1` stalk at `(∞, s̄)` to the degree-one stalk at `x` of `Φ(B)`;
  `localFourierInfinityZeroChartStalkIso_comm` shows that it intertwines the action of the
  global system with that of the local system when `Θ` is equivariant
  (`IsLocalFourierChartEquivariant`), by the Library lemma `stalkComparisonIso_comm`.
- `localFourierInfinityZeroStalkIso ℓ ψ T₀ bc K V e t ht θ hθ`: the case
  `B = (localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V)` and
  `Θ = localFourierChartComparison ℓ ψ .infinityZero T₀ bc K (e.shiftedSourceIso ℓ).hom t θ`;
  its target is `localFourierInfinityZero ℓ ψ V`.
- `localFourierInfinityZeroStalkIso_comm`: if the chart comparison is equivariant for a
  system `S₀` on the global chart and the local system `T₀`, the isomorphism intertwines the
  action of any system `S` on the strict finite chart (with `S.IsSystem`) with
  `localFourierInfinityZeroAction ℓ ψ T V` for any local system `T`. The actions of `S` and
  `S₀` agree at `(∞, s̄)` because the special fibre of the global kernel vanishes there
  (`isZero_localFourierGlobalKernel_specialStalk`), and those of `T₀` and `T` agree by
  `localFourierStalkAction_eq_of_systems`.
- `shiftedSourceIso_naturality_infinityZero`: if representatives `e`, `e'` intertwine
  `L(q)^*(g)` with `h⟦1⟧` for `g : K ⟶ K'` and `h : V ⟶ V'`, the shifted source
  identifications intertwine the shifted source restriction of `g` with the extension by zero
  of `h`. The source identification at `(∞,0')` is `Dj_!(e)` followed by the shift
  compatibility of `Dj_!`, so the two shift lemmas above apply.
- `finiteFourierOriginChartStalkMap_eq_of_isFunctorial`: any two functorial systems on the
  strict finite chart at the origin induce the same map `finiteFourierOriginChartStalkMap` of
  stalk complexes at `(∞, s̄)`.
- `localFourierInfinityZeroStalkIso_naturality_of_chart`: given the naturality square of the
  chart comparisons of `(K, e)` and `(K', e')` after pullback to `x`, for the map of global
  kernels induced by `g` and the map of local kernels induced by `Dj_!(h)`, the isomorphisms
  `localFourierInfinityZeroStalkIso` intertwine the stalk map of `g` for `S₀` with
  `localFourierStalkMap ℓ ψ .infinityZero T₀` of `h`. This is `stalkComparisonIso_naturality`.
- `localFourierInfinityZeroStalkIso_naturality`: the same square for any functorial system `S`
  on the strict finite chart at the origin and any local system `T`, by
  `finiteFourierOriginChartStalkMap_eq_of_isFunctorial` and
  `localFourierStalkMap_eq_of_systems`. This is the naturality clause of
  `LocalFourierInfinityZeroNaturalStalkStatement` for the family
  `localFourierInfinityZeroStalkIso`.
