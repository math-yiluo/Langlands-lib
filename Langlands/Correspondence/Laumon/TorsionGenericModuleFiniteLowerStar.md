# The generic Galois module of a finite étale direct image

Module `Langlands.Correspondence.Laumon.TorsionGenericModuleFiniteLowerStar`.

## Statement proved

`Langlands.Henniart.Laumon.TorsionGenericModuleFiniteLowerStarStatement` (module
`Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction`), proved by the theorem
`Langlands.Henniart.Laumon.torsionGenericModuleFiniteLowerStar_of_separableFiniteEtaleStalk`.

Let `f : Y ⟶ X` be a finite morphism of integral schemes, `U ⊆ X` a nonempty open whose preimage
`V = f⁻¹(U)` is nonempty and over which `f` is étale (`f|_U : V ⟶ U` is étale), with
`f(η_Y) = η_X` for the generic points (`hgen`), so that `L = K(Y)` is a `K = K(X)`-algebra through
`f.functionFieldMap hgen`. Let `τ : L^sep ≅ K^sep` be a ring isomorphism of the separable closures
restricting to the identity of `K` (`hτ`). For every commutative ring `Λ` and every étale sheaf
`G` of `Λ`-modules on `V`, the generic Galois module of `(f|_U)_* G` (`torsionGenericModule`: the
fibre at `Spec K^sep ⟶ Spec K` of the pullback to the generic point `Spec K ⟶ U`, with its action
of `Gal(K^sep/K)`) is isomorphic, as an action on an abelian group, to the module coinduced
(`coinducedAction`) from the generic Galois module of `G` along
`galoisTransportHom τ hτ : Gal(L^sep/L) → Gal(K^sep/K)`, `σ ↦ τ σ τ⁻¹`.

Over the generic point, `f` is the spectrum of the finite separable extension `L/K`.
The coinduction isomorphism accounts for the generic class multiplier `[L : K]` used in the proof
of §4, Lemme 1 of Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des
variétés abéliennes*, Séminaire Bourbaki 286 (1965), printed p. 134. The same proof invokes the
conductor identity of §1, Proposition 1 (c), printed p. 131. The proof of Lemme 2, printed p. 134,
gives the functions with right translation explicitly for a constant source sheaf on a finite
Galois cover.

## Proof

The general part (namespace `Langlands.Henniart.Laumon.GenericModuleCoinduction`) fixes a
morphism `g : T ⟶ S`, fields `K`, `L` with `K → L`, points `ηS : Spec K ⟶ S` and
`ηT : Spec L ⟶ T` with `ηT ≫ g = Spec (K → L) ≫ ηS`, separably closed fields `Ks ⊇ K` and
`Ls ⊇ L` and a ring isomorphism `τ : Ls ≅ Ks` over `K`. Write `s = Spec Ks ⟶ Spec K ⟶ S`,
`t₀' = Spec Ls ⟶ Spec L ⟶ T`, and `t₀ = Spec τ ≫ t₀'` (`basePoint`), a geometric point of `T` over
`s` (`basePoint_comp`).

1. **Galois modules as stalks** (`galoisFiberIso`, `galoisFiberIso_inv_precompHom`). For
   `h : Spec L ⟶ X`, a separably closed `Ω ⊇ L` and a sheaf `F` of `Λ`-modules on `X`, the fibre
   of `h^* F` at the Galois point `Spec Ω ⟶ Spec L` is the stalk of `F` at
   `Spec Ω ⟶ Spec L ⟶ X` (from `GrothendieckTopology.Point.sheafFiberCompIso`,
   `uliftSheafFiberIso` and `Etale.upperStarCompSheafFiberIso`; this is the construction of
   `galoisFiberUpperStarIso` of `Langlands.Correspondence.Laumon.TorsionBoundaryConjugation`,
   which assumes `Λ` a field). On germs, a section of `F` over `V` goes to the
   germ of its image under the unit of `h^* ⊣ h_*` (`toPresheafFiber_galoisFiberIso_inv`), and
   `σ ∈ Gal(Ω/L)` acts on the fibre through the map of stalks along
   `Spec σ : Spec Ω ⟶ Spec Ω` (`precompHom` of `Langlands.Geometry.SeparableFiniteEtaleStalk`),
   by `pointSmallEtaleFiberEtaleIso_inv_app_galoisOverHom` (of the same module).
2. **The coinducing map** (`coinducedFun`). A germ `v` of `g_* G` at `s` gives the function
   `x ↦ T(r_{t₀}(x · v))` on `Gal(Ks/K)`, where `x · v` is the image of `v` under the map along
   `Spec x`, `r_{t₀}` restricts germs of `g_* G` at `s` to germs of `G` at `t₀` (`stalkRestrict`
   of `Langlands.Geometry.SeparableFiniteEtaleStalk`), and `T` is the map of stalks of `G` along
   `Spec τ⁻¹`, from `t₀` to `t₀'` (`specMap_symm_comp_basePoint`).
   * Equivariance (`coinducedFun_precompHom`): the function of `σ · v` is `x ↦ f(x σ)`, since the
     maps along `Spec x` and `Spec σ` compose to the map along `Spec (x σ)`
     (`precompHom_comp_apply`, `galoisOverHom_mul_left`).
   * Coinduction condition (`coinducedFun_galoisTransportHom_mul`): the value at
     `τ σ τ⁻¹ · x` is `σ` applied to the value at `x`. Indeed `Spec (τ σ τ⁻¹)` fixes `t₀`
     (`specMap_galoisTransportHom_comp`), restriction of germs commutes with the maps along
     `Spec (τ σ τ⁻¹)` (`stalkRestrict_precompHom_apply`), and `T` intertwines the map along
     `Spec (τ σ τ⁻¹)` at `t₀` with the map along `Spec σ` at `t₀'`
     (`precompHom_symm_galoisTransportHom`).
3. **Bijectivity** (`coinducedFun_injective`, `coinducedFun_surjective`). Assume `g` finite
   étale, `Gal(Ks/K)` transitive on the geometric points of `T` over `s` (hypothesis `htrans`) and
   `ηT` a monomorphism. The stalk of `g_* G` at `s` is the product of the stalks of `G` at the
   geometric points `t` of `T` over `s` through the maps `r_t` (`bijective_stalkRestrict`). If
   `Spec x ≫ t = t₀`, the value at `x` is `T` applied to the image of `r_t v` along `Spec x`
   (`coinducedFun_eq_of_comp`), and both maps are bijective (`bijective_precompHom_apply`). This
   gives injectivity. For surjectivity, a function `φ` satisfying the coinduction condition gives
   a germ `u_t` at each `t` (through a chosen `x_t` with `Spec x_t ≫ t = t₀`), hence a germ `v`
   of `g_* G` at `s`; its function agrees with `φ` at every `x`: with `t = Spec x⁻¹ ≫ t₀`, the
   element `x x_t⁻¹` fixes `t₀`, so it equals `τ σ τ⁻¹` for some `σ ∈ Gal(Ls/L)`
   (`exists_galoisTransportHom_eq`: `τ⁻¹ x x_t⁻¹ τ` fixes `Spec Ls ⟶ Spec L ⟶ T`, so, `ηT` being
   a monomorphism, it fixes `L`), and the coinduction condition for both functions concludes.
4. **The isomorphism of actions** (`coinducedFunAt`, `coinducedHom`, `coinducedHom_bijective`,
   `nonempty_iso_coinducedAction`). Transporting `coinducedFun` through `galoisFiberIso` on both
   sides gives an additive map from the Galois module of `ηS^* g_* G` to the coinduced module,
   bijective by step 3 and equivariant by step 2 and step 1; `Action.mkIso` makes it an
   isomorphism of actions.
5. **Transitivity at the generic points** (`exists_galoisOverHom_comp_eq_basePoint`). Take
   `g = f|_U`, `ηS` and `ηT` the generic points `Spec K(X) ⟶ U` and `Spec K(Y) ⟶ V`
   (`curveGenericPoint`), `Ks = K^sep`, `Ls = L^sep`. The geometric points of `V` over `s` are the
   points `Spec ψ ≫ ηT` for the `K`-embeddings `ψ : L → K^sep` (`algHomToGeometricFiber_bijective`
   of `Langlands.Correspondence.Laumon.TorsionGenericRankFiniteLowerStar`), and `t₀` is the one
   for `φ = τ ∘ (L → L^sep)`. As `K^sep` is normal over `K`, the `K`-embedding `φ` extends along
   `ψ` to an automorphism `x` of `K^sep` over `K` (`AlgHom.liftNormal`), that is
   `x ∘ ψ = φ`, so `Spec x ≫ Spec ψ ≫ ηT = t₀` (`specMap_ofHom_comp`).
6. **Conclusion** (`torsionGenericModuleFiniteLowerStar_of_separableFiniteEtaleStalk`). The compatibility of the generic points
   is `curveGenericPoint_comp_morphismRestrict` and `Spec K(Y) ⟶ V` is a monomorphism
   (`mono_curveGenericPoint`), both from
   `Langlands.Correspondence.Laumon.TorsionGenericRankFiniteLowerStar`; step 4 with step 5 gives
   the statement.
