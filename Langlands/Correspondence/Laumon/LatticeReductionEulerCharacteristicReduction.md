# The Euler characteristic of a lattice reduction: proof of the reduction

The module `Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicReduction`,
namespace `Langlands.Henniart.Laumon`, proves
`LatticeReductionEulerCharacteristicReductionStatement` (module
`Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs`): the uniqueness
statement `FiniteLocallyConstantGenericIsoStatement` and the existence statement
`LatticeReductionModelStatement` imply `LatticeReductionEulerCharacteristicStatement` (module
`Langlands.Correspondence.Laumon.LisseTorsionModelInputs`). The two inputs are hypotheses of the
theorem; this module does not prove them.

## Results

| Declaration | Statement |
| --- | --- |
| `torsionCompactEulerCharacteristic_eq_of_iso` | for a field `Λ`, a field `k`, a scheme `Y`, a morphism `f : Y ⟶ Spec k` with `HasCompactification f` and an isomorphism `e : G₁ ≅ G₂` of étale sheaves of `Λ`-modules on `Y`, `torsionCompactEulerCharacteristic Λ f G₁ = torsionCompactEulerCharacteristic Λ f G₂` |
| `rep_nonempty_iso_of_toMatrix_eq` | for a field `Λ`, a group `Γ`, representations `V W : Rep Λ Γ` and bases `bV`, `bW` indexed by `Fin n` with `LinearMap.toMatrix bV bV (V.ρ g) = LinearMap.toMatrix bW bW (W.ρ g)` for all `g`, `Nonempty (V ≅ W)` |
| `latticeReductionEulerCharacteristicReduction` | `LatticeReductionEulerCharacteristicReductionStatement` |

## The proofs

**`torsionCompactEulerCharacteristic_eq_of_iso`.** By definition (module
`Langlands.Correspondence.Laumon.EulerPoincare`), `torsionCompactEulerCharacteristic Λ f G` is
the `finsum` `∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank Λ (torsionCompactCohomology Λ f G i) : ℤ)`.
For an arbitrary étale sheaf `G`, which is all the lemma assumes, this need not be an alternating
sum of ordinary dimensions: `Module.finrank` is `0` on an infinite-dimensional module, and
`finsum` is `0` when the function has infinite support. The proof does not use finiteness; it
shows that the two signed `Module.finrank` functions of `i` are equal, so their `finsum` values
agree whatever they are. `torsionCompactCohomology Λ f G i` is the image of `G` under the
composite of three functors: the étale pullback `Etale.upperStar` along the projection
`Y_k̄ → Y`, the inclusion `DerivedCategory.singleFunctor _ 0` in degree `0`, and
`Etale.compactlySupportedCohomology` in degree `i`. After unfolding the definition, `congr` and
`funext` reduce the goal to the equality of the `Module.finrank` terms for each `i`. Applying
`Functor.mapIso` of the three functors to `e` gives an isomorphism in `ModuleCat Λ`, hence a
`Λ`-linear equivalence (`Iso.toLinearEquiv`), and `LinearEquiv.finrank_eq` gives equal
`Module.finrank` for every `i` (both `0` in infinite dimension).

**`rep_nonempty_iso_of_toMatrix_eq`.** Let `e : V ≃ₗ[Λ] W` be `bV.repr` followed by the inverse
of `bW.repr`, so that `e (bV j) = bW j` and `bW.repr (e v) = bV.repr v`. To check
`e ∘ g = g ∘ e` on `V` it suffices, by `Module.Basis.ext` and `Module.Basis.ext_elem`, to compare
the `bW`-coordinates of both sides at each `bV j`. By `LinearMap.toMatrix_apply` the `i`-th
`bW`-coordinate of `g (e (bV j)) = g (bW j)` is the `(i, j)` entry of the matrix of `g` on `W`,
and that of `e (g (bV j))` is the `i`-th `bV`-coordinate of `g (bV j)`, the `(i, j)` entry of the
matrix of `g` on `V`; they agree by hypothesis. So `e` underlies an equivalence of
representations `Representation.Equiv.mk e _`, and Mathlib's `Rep.mkIso` turns it into an
isomorphism in `Rep Λ Γ`.

**`latticeReductionEulerCharacteristicReduction`.** Assume the two inputs, and let `k`, `ℓ`,
`X`, `U`, `Λ`, `F` and a finite locally constant `F₀` with `IsLatticeReduction Λ U ℓ F F₀` be
given. Unpacking `IsLatticeReduction` gives `E`, `φ : 𝒪_E →+* Λ`, `n`, the bases `b` of
`genericMonodromy X U ℓ F` and `b₀` of `torsionGenericMonodromy Λ U F₀`, and matrices `A g` such
that `g` acts by the image of `A g` in the basis `b` and by `(A g).map φ` in the basis `b₀`.

1. `LatticeReductionModelStatement`, applied to `k`, `ℓ`, `X`, `U`, `F`, `E`, `n`, `b`, `A`, the
   first half of the matrix condition, `Λ` and `φ`, gives a finite locally constant sheaf `G`, a
   basis `b₁` of `torsionGenericMonodromy Λ U G` in which `g` acts by `(A g).map φ`, and the
   equality `torsionCompactEulerCharacteristic Λ (openOver X U).hom G =
   compactEulerCharacteristic k ℓ (openOver X U) (lisseComplex ℓ U F)`.
2. `rep_nonempty_iso_of_toMatrix_eq` with the bases `b₁` and `b₀`, whose matrices both equal
   `(A g).map φ`, gives an isomorphism
   `torsionGenericMonodromy Λ U G ≅ torsionGenericMonodromy Λ U F₀`.
3. The hypotheses of `FiniteLocallyConstantGenericIsoStatement` for `C = X.left` and the open
   `U`: `IsIntegral X.left` is a hypothesis of the target; `IsLocallyNoetherian X.left` follows
   from `LocallyOfFiniteType.isLocallyNoetherian` applied to `X.hom`, as `Spec k` is locally
   noetherian; every local ring of `X.left` is integrally closed by
   `AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk` (module
   `Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Smooth_isDomain_and_isIntegrallyClosed_stalk`),
   applied to the smooth morphism `X.hom` (`SmoothOfRelativeDimension.smooth`) over the affine
   scheme `Spec k`, whose ring of global sections is made a field through
   `Scheme.ΓSpecIso`. The input then gives `G ≅ F₀`.
4. `torsionCompactEulerCharacteristic_eq_of_iso` for this isomorphism and the equality of step 1
   give the target equality.

The theorem's axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Declarations used

From the Library: `LatticeReductionEulerCharacteristicReductionStatement`,
`FiniteLocallyConstantGenericIsoStatement` and `LatticeReductionModelStatement` (module
`Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs`);
`LatticeReductionEulerCharacteristicStatement`, `IsLatticeReduction` and
`torsionGenericMonodromy` (module `Langlands.Correspondence.Laumon.LisseTorsionModelInputs`);
`torsionCompactEulerCharacteristic` and `torsionCompactCohomology` (module
`Langlands.Correspondence.Laumon.EulerPoincare`);
`AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk`.

From weil-conjectures: `AlgebraicGeometry.Etale.upperStar` and
`AlgebraicGeometry.Etale.compactlySupportedCohomology`.

From Mathlib: `LocallyOfFiniteType.isLocallyNoetherian`, `SmoothOfRelativeDimension.smooth`,
`Scheme.ΓSpecIso`, `DerivedCategory.singleFunctor`, `Iso.toLinearEquiv`, `finsum`,
`Module.finrank`, `LinearEquiv.finrank_eq`, `LinearMap.toMatrix_apply`, `Module.Basis.ext`,
`Module.Basis.ext_elem`, `Representation.Equiv.mk` and `Rep.mkIso`.

The module imports `Langlands.MathlibBase`,
`Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs` and
`Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Smooth_isDomain_and_isIntegrallyClosed_stalk`,
and sets the same local instance options as `LisseTorsionModelInputs`.
