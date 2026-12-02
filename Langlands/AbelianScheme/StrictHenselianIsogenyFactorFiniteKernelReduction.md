# The finite-kernel map from five focused statements

The module proves
`Langlands.AbelianScheme.strictHenselianIsogenyFactorFiniteKernel_of_prerequisites`:
`StrictHenselianIsogenyFactorFiniteKernelStatement` holds, in every universe
`u`, as soon as the following five propositions hold in that universe.

- `StrictHenselianFiniteSeparableDvrExtensionStatement`
  (`Langlands/CommutativeAlgebra/StrictHenselianFiniteSeparableDvrExtensionStatement.lean`):
  a discrete valuation ring of a finite separable extension of the fraction
  field of a strictly Henselian discrete valuation ring, dominating it, is
  strictly Henselian.
- `UnipotentMonodromyDivisibleTorsionStatement`
  (`Langlands/AbelianScheme/UnipotentMonodromyDivisibleTorsionStatement.lean`):
  under unipotent monodromy on the rational `ℓ`-adic Tate module,
  `ℓ`-divisible `ℓ`-power torsion points over a finite separable extension
  are rational.
- `NeronDivisibleTorsionSpecializationStatement`
  (`Langlands/AbelianScheme/NeronDivisibleTorsionSpecializationStatement.lean`):
  a homomorphism `ψ` from the geometric special identity component of the
  Néron model of `A` to the semiabelian identity component `G'` coming from
  the Néron model of `J_{L'}`, such that the endomorphism `ε₀` of `G'`
  induced by `f ≫ i` maps every `ℓ`-power torsion point into the image of `ψ`.
- `NeronIsogenyFactorImageDimensionStatement`
  (`Langlands/AbelianScheme/NeronIsogenyFactorImageDimensionStatement.lean`):
  the image of `ε₀` has topological Krull dimension at least `dim A`.
- `SemiabelianTorsionImageFiniteKernelStatement`
  (`Langlands/AbelianScheme/SemiabelianTorsionImageFiniteKernelStatement.lean`):
  over an algebraically closed field, these two properties force `ψ` to have
  finite kernel.

The theorem is a conditional proof: its five hypotheses are exactly these
propositions, and it uses no other unproved input. It follows steps 0–4 of the
argument on the page of `StrictHenselianIsogenyFactorFiniteKernelStatement`
(`Langlands/AbelianScheme/StrictHenselianIsogenyFactorFiniteKernelStatement.md`),
after Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §7.3 and §7.4.

## The proof

Fix the data of the target statement: `W`, `L`, `A`, `N`, `ℓ`, the monodromy
hypothesis, `J`, `f`, `i`, `n` with `i ≫ f = n • 𝟙 A`, `L'`, `W'`, the Néron
model `N'` of `J_{L'}` with geometric semiabelian reduction, and the relative
identity component `j : G ⟶ N.geometricSpecialFibre`. Write `k` and `k'` for
the residue fields of `W` and `W'` and `k̄` for `AlgebraicClosure k`.

1. *Strict henselianity.* The first hypothesis, applied to `W`, `L`, `L'` and
   `W'`, gives `HenselianLocalRing W'` and `IsSepClosed k'`; these are the
   instances the third hypothesis requires.
2. *A geometric point of `W'` over `k̄`.* Packaging `W'` as a
   `FiniteDvrExtension W L`, the Library lemma
   `FiniteDvrExtension.isAlgebraic_residue` shows that `k'` is algebraic over
   `k`; hence so is `AlgebraicClosure k'`, and `IsAlgClosed.lift` gives a
   `k`-algebra map `σ : AlgebraicClosure k' → k̄`. Its restriction
   `τ : k' → k̄` satisfies `τ.comp (ResidueField.map (algebraMap W W')) =
   algebraMap k k̄`, and defines
   `γ = Spec.map (CommRingCat.ofHom τ) ≫ Spec.algebraMap W' k'`.
3. *Transport of the semiabelian identity component.* The hypothesis
   `N'.HasGeometricSemiabelianReduction` gives a relative identity component
   `i'' : J'' ⟶ N'.geometricSpecialFibre` over `AlgebraicClosure k'` and a
   `SplitSemiabelianPresentation` of `J''`. With
   `φ = Spec.map (CommRingCat.ofHom σ)` one has
   `φ ≫ geometricSpecialPoint W' = γ`, so the base change of the geometric
   special fibre of `N'` along `φ` is isomorphic to the base change of
   `N'.group` along `γ` (`commBaseChangeCompIso`, `commBaseChangeEqIso`).
   Put `G' = (CommGroupScheme.baseChange φ).obj J''` with the base-changed
   presentation (`SplitSemiabelianPresentation.baseChange`) and let `j'` be
   the base change of `i''` followed by that isomorphism. It is a relative
   identity component by `IsRelativeIdentityComponent.baseChange` and
   `IsRelativeIdentityComponent.comp_iso`. The base change lemma needs `J''`
   geometrically connected over `AlgebraicClosure k'`:
   `RelativeIdentityComponent.smoothExistence`, applied to the smooth
   geometric special fibre of `N'`, gives a geometrically connected relative
   identity component, and `IsRelativeIdentityComponent.geometricallyConnected`
   transfers geometric connectedness from it to `J''`.
4. *The endomorphisms.* `NeronModel.exists_hom_extension` extends the base
   change of `f ≫ i` to an endomorphism `ε` of `N'.group`, and
   `IsRelativeIdentityComponent.exists_comp_eq` restricts the base change of
   `ε` along `γ` to an endomorphism `ε₀` of `G'` with
   `ε₀ ≫ j' = j' ≫ (CommGroupScheme.baseChange γ).map ε`.
5. *Torsion (steps 1 and 3 of the argument).* `ℓ` is a unit in `L` because it
   is a unit in `W`. The second hypothesis, applied to `A`, `L` and `L'`,
   yields the rationality assumption of the third, which then gives
   `ψ : G ⟶ G'` such that `ε₀` maps every `k̄`-point of `G'` of `ℓ`-power
   order into the image of the `k̄`-points of `G` under `ψ`.
6. *Dimension (step 2).* Let `d` be the relative dimension of `A`
   (`exists_hasRelativeDimension_of_field`). The base changes of `A`, `J`,
   `f` and `i` to `L'` satisfy the hypotheses of the fourth statement: `A_{L'}`
   has relative dimension `d` (`hasRelativeDimension_baseChange`), and
   `i_{L'} ≫ f_{L'} = n • 𝟙` because base change is additive
   (`Functor.map_nsmul`). It gives `d ≤ topologicalKrullDim` of the image
   of `ε₀`.
7. *Finite kernel (step 4).* The group `G` is smooth of relative dimension
   `d` over `k̄`: the geometric special fibre of `N` has relative dimension `d`
   (`NeronModel.smoothOfRelativeDimension`, stable under base change) and `j`
   is an open immersion. It is quasi-compact because the geometric special
   fibre of `N` is of finite type over a field, hence a Noetherian scheme,
   and `G` is an open subspace of it. Finally `ℓ ≠ 0` in `k̄`, as the image of
   a unit of `W`. The fifth statement, applied to `G`, `G'`, `ψ`, `ε₀` and the
   results of steps 5 and 6, shows that the kernel of `ψ` is finite; together
   with the presentation of `G'` this is the conclusion of the target.
