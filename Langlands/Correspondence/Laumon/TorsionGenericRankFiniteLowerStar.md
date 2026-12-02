# The generic rank of a finite direct image

Module `Langlands.Correspondence.Laumon.TorsionGenericRankFiniteLowerStar`.

## Statement proved

`Langlands.Henniart.Laumon.TorsionGenericRankFiniteLowerStarStatement` (module
`Langlands.Correspondence.Laumon.TorsionFinitePushforwardReduction`), proved by the theorem
`Langlands.Henniart.Laumon.torsionGenericRankFiniteLowerStar`.

Let `f : D ⟶ C` be a finite morphism of integral schemes, `U ⊆ C` a nonempty open whose preimage
`V = f⁻¹(U)` is nonempty and over which `f` is étale (`f|_U : V ⟶ U` is étale), with
`f(η_D) = η_C` for the generic points (`hgen`), so that `K(D)` is a `K(C)`-algebra through the
map of function fields `f.functionFieldMap hgen`. For every field `Λ` and every étale sheaf `G`
of `Λ`-modules on `V`,

`rank((f|_U)_* G) = [K(D) : K(C)] · rank(G)`,

where `rank` is `torsionGenericRank` (module `Langlands.Correspondence.Laumon.EulerPoincare`): the
dimension over `Λ` of the stalk at the geometric generic point `Spec K^sep ⟶ U`
(`curveGeometricGenericPoint`), with `K^sep` the separable closure of the function field.

This is the computation of the generic rank of `f_* G` in Raynaud's proof of Lemme 1
(M. Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
abéliennes*, Séminaire Bourbaki 286, 1965, §4): over the generic point, `f` is the spectrum of
the finite separable extension `K(D)/K(C)`, and the stalk of `f_* G` there is the induced
module, of dimension `[K(D) : K(C)] · rank(G)`. The statement holds for any field `Λ`, and the
morphism `f` need not be a morphism of curves.

## Proof

Let `Ω` be an algebraic closure of `K(C)` and `ȳ : Spec Ω ⟶ U` the geometric generic point
`Spec Ω ⟶ Spec K(C) ⟶ U`.

1. **Changing the geometric generic point** (`genericSheafFiberIso`,
   `torsionGenericRank_eq_finrank_sheafFiber`). For a separably closed field `M` over `K(C)`,
   the stalk of an étale sheaf `F` on `U` at `Spec M ⟶ Spec K(C) ⟶ U` is the stalk of the
   pullback of `F` to `Spec K(C)` at `Spec M ⟶ Spec K(C)`
   (`AlgebraicGeometry.Etale.upperStarCompSheafFiberIso`), and stalks on the small étale site of
   `Spec K(C)` at `Spec K(C)^sep` and at `Spec M` agree through a `K(C)`-embedding
   `K(C)^sep ⟶ M` (`Langlands.Geometry.FieldEtaleStalkChange.sheafFiberIso`). Hence the rank of
   `F` is the dimension of its stalk at `Spec M ⟶ U`; this is used for `M = Ω` on `U` and on
   `V`.
2. **The stalk of a finite direct image.** The stalk of `(f|_U)_* G` at `ȳ` is the product of
   the stalks of `G` at the geometric points `t : Spec Ω ⟶ V` with `t ≫ f|_U = ȳ`
   (`AlgebraicGeometry.Etale.stalkIsoPi`, for the finite morphism `f|_U` and the algebraically
   closed field `Ω`), a finite set
   (`AlgebraicGeometry.Scheme.Hom.GeometricFiber.finite`).
3. **The geometric fibre over the generic point.** Such a point `t` maps to a point of `D` over
   the generic point of `C`, which for the finite morphism `f` is the generic point of `D`
   (`geometricFiber_apply_closedPoint`, by `Scheme.Hom.eq_genericPoint_of_apply_eq`). A morphism
   `t : Spec Ω ⟶ V` whose closed point goes to the generic point is
   `Spec ψ ≫ (Spec K(D) ⟶ V)` for a ring map `ψ : K(D) ⟶ Ω`
   (`exists_eq_SpecMap_comp_curveGenericPoint`, from the description of morphisms out of the
   spectrum of a local ring, `Scheme.Spec_stalkClosedPointTo_fromSpecStalk`). The generic point
   `Spec K(D) ⟶ V` followed by `f|_U` is `Spec` of the map of function fields followed by the
   generic point `Spec K(C) ⟶ U` (`curveGenericPoint_comp_morphismRestrict`), and
   `Spec K(C) ⟶ U` is a monomorphism (`mono_curveGenericPoint`, since
   `Spec 𝒪_{C, η} ⟶ C` is a preimmersion), so `ψ` is determined by `t`
   (`SpecMap_comp_curveGenericPoint_injective`), and `t ≫ f|_U = ȳ` says exactly that `ψ` is a
   `K(C)`-algebra map. So `ψ ↦ Spec ψ ≫ (Spec K(D) ⟶ V)` is a bijection from the
   `K(C)`-embeddings `K(D) ⟶ Ω` to the geometric fibre
   (`algHomToGeometricFiber`, `algHomToGeometricFiber_bijective`).
4. **Counting** (`natCard_geometricFiber`). The extension `K(D)/K(C)` is finite since `f` is
   finite (`AlgebraicGeometry.Scheme.Hom.finiteDimensional_functionField`). It is separable:
   `f⁻¹(U) ⟶ D ⟶ C` equals the étale morphism `f|_U : f⁻¹(U) ⟶ U` followed by the open
   immersion `U ⟶ C`; both are formally unramified and locally of finite type, hence so is the
   composite (it need not be quasi-compact, so it need not be of finite type), and therefore
   the extension `K(f⁻¹(U))/K(C)` is separable
   (`Langlands.Henniart.Laumon.isSeparable_functionFieldMap`), and `K(D)` embeds into it over
   `K(C)` (`Langlands.Henniart.Laumon.functionFieldMap_comp`). A finite separable extension has
   exactly `[K(D) : K(C)]` embeddings into the algebraically closed field `Ω`
   (`AlgHom.natCard_of_splits`).
5. **Assembling** (`torsionGenericRankFiniteLowerStar`). By step 3 each factor of step 2 is the
   stalk of `G` at a geometric generic point `Spec Ω ⟶ Spec K(D) ⟶ V`, isomorphic by step 1 to
   the stalk `S` of `G` at the geometric generic point `Spec K(D)^sep ⟶ V`. So the stalk of
   `(f|_U)_* G` at `ȳ` is isomorphic to `S^n` with `n` the number of geometric points, and over
   the field `Λ` its dimension is `n · dim S` (`rank_fun_eq_lift_mul`; if `S` is infinite
   dimensional both sides are `0`, as `finrank` is `0` there). With step 4, `n = [K(D) : K(C)]`.
