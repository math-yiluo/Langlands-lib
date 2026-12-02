# The monodromy of the direct image along a finite separable extension of fields

Module `Langlands.Correspondence.Laumon.FieldPushforwardMonodromy`, namespace
`Langlands.Henniart.Laumon`.

## Setting

`L / K` is a finite separable field extension, `ΩK` and `ΩL` are separable closures of `K` and
`L`, `K` acts on `ΩL` through `L` (`[Algebra K ΩL] [IsScalarTower K L ΩL]`), and
`τ : ΩL ≃+* ΩK` is a ring isomorphism restricting to the identity of `K` (`hτ`). The morphism
`g : Spec L → Spec K` is `Spec.map (algebraMap K L)`. Lisse sheaves, their monodromy
representations `fieldMonodromyRepresentation` and the monodromy functor
`fieldMonodromyFunctor` are those of `Langlands.Correspondence.Laumon.FieldMonodromy`.

## Definitions

- `isFinite_specMap_algebraMap`, `etale_specMap_algebraMap` (instances): `g` is finite, and
  étale when `L / K` is separable.
- `lisseLowerStar ℓ K L G`: the direct image `g_* G` of a lisse sheaf `G` on `Spec L`, as a lisse
  sheaf on `Spec K` (weil-conjectures's `IsAdicLisseSheaf.lowerStar_of_finite_etale`).
- `galoisTransportSymm τ hτ : ΩK →ₐ[K] ΩL`: the inverse `τ⁻¹` as a `K`-algebra map;
  `galoisTransportSymm_galoisTransportHom`: `τ⁻¹ (τ σ τ⁻¹ x) = σ (τ⁻¹ x)`.
- `lisseUpperStarMap ℓ a`: the inverse image on `Spec L` of a morphism of lisse sheaves on
  `Spec K`.
- `fieldMonodromyTransportEquiv ℓ τ hτ F` and `fieldMonodromyTransportIso`: the monodromy of the
  inverse image of `F` to `Spec L` is the restriction of the monodromy of `F` along
  `galoisTransportHom τ hτ : Gal(ΩL/L) → Gal(ΩK/K)`, `σ ↦ τ σ τ⁻¹`, through the stalk
  comparison `fieldMonodromyBaseChange` for the embedding `τ⁻¹`
  (`Langlands.Correspondence.Laumon.FieldMonodromyBaseChange`);
  `fieldMonodromyTransportIso_naturality`: this isomorphism is natural in `F`.
- `lisseLowerStarCounit ℓ G`: the counit `g^* g_* G ⟶ G` of the adjunction `g^* ⊣ g_*`
  (`adicUpperStarLowerStarAdjunction`), on lisse sheaves.
- `lisseLowerStarInduceHom ℓ τ hτ G`: the map from the monodromy of `g_* G` to the
  representation `induceAlong (galoisTransportHom τ hτ) _ (monodromy of G)` attached by Frobenius
  reciprocity (`induceAlongLift`, `Langlands.Weil.Representation.InductionAlongReciprocity`) to
  the composite of `fieldMonodromyTransportIso` and the monodromy of the counit:
  `v ↦ (x ↦ ε(bc(x • v)))`.

## Statements

- `restrict_map_comp_lisseLowerStarInduceHom_comp_eval`: for `a : F ⟶ g_* G`, the restriction
  of `M_K(a) ≫ lisseLowerStarInduceHom` followed by evaluation at the identity is
  `fieldMonodromyTransportIso F` followed by the monodromy of `g^* a ≫ ε`.
- `lisseUpperStarMap_comp_lisseLowerStarCounit`: `g^* a ≫ ε` is the inverse adjunction bijection
  applied to `a`.
- `nonempty_equiv_fieldMonodromyRepresentation_lisseLowerStar ℓ τ hτ G`: **the monodromy of a
  finite separable direct image is induced**: the monodromy representation of `g_* G` is
  equivalent to `induceAlong (galoisTransportHom τ hτ) _ (fieldMonodromyRepresentation ℓ L ΩL G)`.

This is an `ℓ`-adic comparison for an arbitrary finite separable extension `L / K` and an
arbitrary lisse sheaf on `Spec L`. Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et
cohomologie des variétés abéliennes*, Séminaire Bourbaki 286
(`raynaud-1965-bourbaki-286-euler-poincare`), §4, treats an analogue in the proof of Lemme 2
(printed p. 134). There `K' / K` is a finite Galois extension and `A'` is a constant finite sheaf
killed by `ℓ` on the normalization `C'` of a curve `C` in `K'`, with `f : C' → C`. Raynaud writes
`G` for `Gal(K'/K)` and lets `R = 𝔽_ℓ[G]` act on `A'`. For `A = f_* A'`, he describes the
restriction `A_η` of `A` to the generic point `η` of `C`. It is defined by the induced
`(G, R)`-bimodule `A_η̄ = Hom(G, M')`, where `M'` is the stalk of `A'` at a geometric generic
point of `C'`. `G` acts on it by right translation, `(g·u)(h) = u(hg)`. This is a finite-group
induced module. Raynaud does not state the general comparison proved here. The proof below uses
the adjunction `g^* ⊣ g_*` and Frobenius reciprocity
(`Langlands.Weil.Representation.InductionAlongReciprocity`).

## Proof

Write `M_K`, `M_L` for the monodromy functors, `P = g_* G`, `Q` for the induced representation
and `Φ = lisseLowerStarInduceHom`. The functors `M_K`, `M_L` are full and faithful and every
ℓ-adically continuous representation is equivalent to some `M_K F₀`
(`fieldMonodromyFunctor_full`, `fieldMonodromyFunctor_faithful`,
`exists_fieldMonodromyRepresentation_equiv`, with `fieldGaloisToAut_isHomeomorph`).

1. `Q` is ℓ-adically continuous (`isLadicContinuous_induceAlong`, with
   `isOpen_range_galoisTransportHom`, `continuous_rangeInverse_galoisTransportHom` and the
   continuity of `M_L G`), so `Q ≅ M_K F₀` for a lisse sheaf `F₀` (isomorphism `e`).
2. For `a : F ⟶ P`, `M_K(a) ≫ Φ` corresponds under Frobenius reciprocity to
   `bc_F ≫ M_L(g^* a ≫ ε)`, by the naturality of `fieldMonodromyTransportIso`.
3. Injectivity: if `M_K(a) ≫ Φ = M_K(b) ≫ Φ` for `a, b : P ⟶ P`, then
   `M_L(g^* a ≫ ε) = M_L(g^* b ≫ ε)`, so `g^* a ≫ ε = g^* b ≫ ε` (`M_L` faithful) and `a = b`
   (the adjunction bijection).
4. Surjectivity at `F₀`: the map `bc_{F₀}⁻¹ ≫ (restriction of e) ≫ eval` is `M_L(c)` for some
   `c : g^* F₀ ⟶ G` (`M_L` full); its adjoint `a : F₀ ⟶ P` satisfies `g^* a ≫ ε = c`, so
   `M_K(a) ≫ Φ = e` by uniqueness in Frobenius reciprocity (`induceAlong_hom_ext`).
5. Yoneda: with `b : P ⟶ F₀` the preimage of `Φ ≫ e⁻¹`, `a ≫ b = 𝟙` because `M_K` is faithful,
   and `b ≫ a = 𝟙` by step 3. So `M_K(b) = Φ ≫ e⁻¹` is an isomorphism, hence so is `Φ`, and
   `FiniteRepresentation.equivOfIso` gives the equivalence.
