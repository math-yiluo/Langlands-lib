# Naturality of the generic monodromy as morphisms on the geometric generic fibre

Module `Langlands.Correspondence.Laumon.FieldSectionsMonodromyNatural`. It imports
`InfiniteFourierFieldSectionsHom`, and through it `FieldSectionsMonodromyHom`,
`SepClosedSectionsHomology`, `SchemeSectionsTransport` and `InfiniteFourierGenericSectionsHom`.

## Mathematical content

Those modules identify the stalk at the geometric generic point of a lisse sheaf `G` on
`Spec K`, together with an isomorphism `φ : Hⁿ(C) ≅ G` for a complex `C` on `Spec K`, with the
morphisms `u : Lπ^*(Λ[-n]) ⟶ Lq^* C` on `Spec Ω`, where `Ω` is a separable closure of `K` and
`q : Spec Ω ⟶ Spec K` (`fieldSectionsMonodromyHom`). The map is built from transport to
`Spec Ω̄`, the degree-`n` cohomology at a separably closed point (`sepClosedSectionsHomology`),
the isomorphism `φ` and the passage from module objects to `ℓ`-adic sheaves. They also write the
same map for a complex `M` on a scheme `X` pulled back along `b : Spec K ⟶ X`
(`fieldBaseChangeMonodromyHom`). Finally they identify morphisms on the geometric generic fibre of
the identity chart of the henselian trait with morphisms on `Spec Ω_s`
(`genericToStrictGenericHom`). This module proves that every step is natural: in the complex,
and in the lisse sheaf together with its identification with `Hⁿ` of the complex. Each step is a
restriction, a natural isomorphism or an adjunction step, so each naturality statement follows
from the naturality of the isomorphisms involved.

## Declarations

- `comp_comp_comp_eq_of_squares`: in any category, pasting two commutative squares
  `x ≫ i' = i ≫ z` and `z ≫ j' = j ≫ y` after a common first arrow `w` gives
  `((w ≫ x) ≫ i') ≫ j' = ((w ≫ i) ≫ j) ≫ y`.
- `schemeSectionsTransport_comp_map`: transport along `φ : Y' ⟶ Y` with `φ ≫ a = a'` carries
  `w ≫ La^* f` to `(transport of w) ≫ La'^* f`, by the naturality of the composition isomorphism
  `leftDerivedUpperStarCompOfEq`.
- `sepClosedSectionsHomology_comp_map`: for `f : N ⟶ N'`, `sepClosedSectionsHomology` carries
  `v ≫ Lx^* f` to its value at `v` followed by `x^* Hⁿ(f)`, by the naturality of
  `leftDerivedUpperStarHomologyIso` (the commutation of `Hⁿ` with the derived pullback).
- `adicSectionOfCondensedSection_comp_map`: the passage from a global section of the pullback of
  the module object of an `ℓ`-adic sheaf `H` to a global section of the pullback of `H` is natural
  in `H`. It follows from the naturality of the inverse map `condensedSectionOfAdicSection`
  (`condensedSectionOfAdicSection_comp_map`) and the two inverse identities.
- `adicGlobalSectionOfHom_comp_lisseStalkMap`: for `h : G ⟶ G'` of lisse sheaves on `Spec K`, the
  global section of `t ≫ x̄^* h` at the geometric point `x̄ = fieldGeometricPoint K Ω` is the image
  of the global section of `t` under `lisseStalkMap ℓ K Ω h`.
- `fieldSectionsMonodromyHom_comp_map`: for `f : C ⟶ C'` and `h : G ⟶ G'` with
  `Hⁿ(f) ≫ φ' = φ ≫ h` (on module objects),
  `fieldSectionsMonodromyHom … C' G' n φ' (u ≫ Lq^* f) = lisseStalkMap ℓ K Ω h
  (fieldSectionsMonodromyHom … C G n φ u)`. The proof combines the four lemmas above.
- `fieldBaseChangeMonodromyHom_comp_map`: the same naturality for `fieldBaseChangeMonodromyHom`,
  with `f : M ⟶ M'` on `X`, `γ = q ≫ b` and the compatibility `Hⁿ(Lb^* f) ≫ φ' = φ ≫ h`. It
  reduces to `fieldSectionsMonodromyHom_comp_map` by the naturality of
  `Lγ^* ≅ Lq^* Lb^*`.
- `homologyUpperStarAdicIso_naturality`: the isomorphism `Hⁿ(Lb^* M) ≅ b^* H` attached to
  `ψ : Hⁿ(M) ≅ H` (`homologyUpperStarAdicIso`) is natural for `f : M ⟶ M'` and `g : H ⟶ H'` with
  `Hⁿ(f) ≫ ψ' = ψ ≫ g`: it carries `Hⁿ(Lb^* f)` to `b^* g`. The proof uses the naturality of
  `leftDerivedUpperStarHomologyIso` and of `adicUpperStarCompCondensedModIso`.
- `genericToStrictGenericHom_comp_map`: for `b : Spec (endRing k) ⟶ X₀` and `f : C ⟶ C'` on `X₀`,
  `genericToStrictGenericHom` carries `w ≫ Lε^* (Lb^* f)^nr` to its value at `w` followed by
  `L(j ≫ g)^* f`, where `j ≫ g` is `fourierStrictGenericPoint k ≫ fourierStrictTargetMap b`. The
  two composition isomorphisms give two naturality squares, pasted by
  `comp_comp_comp_eq_of_squares`, and `schemeSectionsTransport_comp_map` handles the transport
  along `𝒳_η̄ ≅ Spec Ω_s`. The proof closes with the tactic `exact_opaque` of
  `Langlands.Tactic.ExactOpaque`, with `pullbackSquareComparison`,
  `derivedUpperStarLowerStarAdjunction` and `leftDerivedUpperStarCompOfEq` as opaque constants,
  so that the comparison of the two spellings of the same morphism does not unfold the derived
  functors.

## References

- P. Deligne, *Le formalisme des cycles évanescents*, in *Groupes de monodromie en géométrie
  algébrique (SGA 7 II)*, LNM 340 (1973), Exposé XIII, (2.1.1)–(2.1.4), printed pp. 98–100.
- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), (2.3.2), printed p. 159.
