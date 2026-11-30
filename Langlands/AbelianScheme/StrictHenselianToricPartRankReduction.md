# The rank form of the toric inclusion from its pinned form

The module `Langlands.AbelianScheme.StrictHenselianToricPartRankReduction` defines the
proposition `StrictHenselianToricPartRankReductionStatement`,

`StrictHenselianToricKernelAugmentationStatement → StrictHenselianToricPartRankStatement`

(at a universe `u`), and proves it as `strictHenselianToricPartRankReduction`. The premise
says that for a monomorphism `t` from the split torus `𝔾_m^μ` to the geometric special fibre
`N_k` of the Néron model, the vectors `sp⁻¹ (V_ℓ(t) w)` lie in the augmentation submodule
`I_U = ⨆ g, range (ρ g - 1)`, where `sp : V ≃ V_ℓ(N_k)` is the specialization of the fixed
part `V`. The conclusion is `μ ≤ dim_ℚ_ℓ (V ⊓ I_U)`. Both propositions take the same data;
their Markdown pages describe them and their source, SGA 7 I, Exposé IX, Théorème 2.4 and
the inclusion (2.4.6).

## Proof

Fix the data of `StrictHenselianToricPartRankStatement`: `W`, `L`, `A`, `N`, `ℓ` with
`hℓ : IsUnit (ℓ : W)`, `μ`, the monomorphism `t`, the geometric point `s : Spec Ω ⟶ Spec L`
and `hu`. Write `k = AlgebraicClosure (ResidueField W)`.

1. The rational Tate module `Tate.PrimeAdic.Rational A (Over.mk s) ℓ` is finite
   dimensional. `A` has some relative dimension `g` (`exists_hasRelativeDimension_of_field`),
   `ℓ` is a unit in `Γ(Spec L, ⊤)` (the case `m = 1` of `hu`), and
   `Tate.PrimeAdic.geometricPrimeAdicRank` gives finite dimension `2g`.
2. `ℓ` is nonzero in `k`: its image in the residue field is a unit, and
   `ResidueField W → k` is injective.
3. `GroupScheme.Tate.PrimeAdic.exists_linearIndependent_rational_splitTorus` (module
   `Langlands.AbelianScheme.Tate.SplitTorusPrimeAdic`) gives a linearly independent family
   `x` indexed by `ULift (Fin μ)` in the rational Tate module of `𝔾_m^μ` at its `k`-points.
4. Let `sp = (N.fixedTateEquiv s ℓ hu).trans (N.specialTateEquiv ℓ hℓ)`, `V` the fixed
   subspace `Tate.PrimeAdic.rationalFixed …` (by definition the infimum of kernels in the
   statement) and `I_U` the supremum of ranges. Define the linear map
   `φ = V.subtype ∘ sp.symm ∘ V_ℓ(t)` into the rational Tate module of `A`, where
   `V_ℓ(t) = GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom t)`.
5. Every `φ w` lies in `V ⊓ I_U`: in `V` because `sp.symm w'` is an element of `V`, and in
   `I_U` by the premise applied to the same data and `w`.
6. `φ` is injective: `V_ℓ(t)` is injective by
   `GroupScheme.Tate.PrimeAdic.rationalMap_injective_of_mono`, since the underlying morphism
   of `t` is a monomorphism; `sp.symm` is an equivalence; and the inclusion of `V` is
   injective.
7. The corestriction `ψ` of `φ` to `V ⊓ I_U` has zero kernel (`LinearMap.ker_codRestrict`),
   so `ψ ∘ x` is a linearly independent family of `μ` vectors in the finite-dimensional
   space `V ⊓ I_U` (`LinearIndependent.map'`). By
   `LinearIndependent.fintype_card_le_finrank`, `μ = card (ULift (Fin μ)) ≤ finrank (V ⊓ I_U)`.

## Provenance

The implication is derived. It is the counting step behind the rank form of (2.4.6) recorded
in the Markdown of `StrictHenselianToricPartRankStatement`: the toric part
`sp⁻¹ (V_ℓ(T_o))` lies in `V ∩ I_U`, and an embedded split torus of rank `μ` contributes a
`μ`-dimensional subspace of it. The Lean proof uses only the injectivity of the maps
involved and the lower bound `dim V_ℓ(𝔾_m^μ) ≥ μ`, not the largest subtorus.
