# The generic monodromy of a finite direct image is induced: proof

Module `Langlands.Correspondence.Laumon.FinitePushforwardMonodromyProof`, namespace
`Langlands.Henniart.Laumon`.

## Statement

`finitePushforwardGenericMonodromy : FinitePushforwardGenericMonodromyStatement.{u}` proves the
statement of `Langlands.Correspondence.Laumon.FinitePushforwardMonodromy`: for a finite morphism
`f : Y → X` of smooth integral curves over a finite field `k` with `K(Y) / K(X)` separable, a
prime `ℓ ≠ char k`, an isomorphism `τ : K(Y)^sep ≃ K(X)^sep` restricting to the identity of
`K(X)`, a bounded constructible `ℓ`-adic complex `K` on `Y`, an integer `i` and nonempty opens
`U ⊆ X`, `V ⊆ Y` on which `𝓗^i(f_! K)` and `𝓗^i(K)` are lisse, the generic monodromy of
`𝓗^i(f_! K)|_U` is equivalent to the representation induced from the generic monodromy of
`𝓗^i(K)|_V` along `galoisTransportHom τ hτ`.

The theorem combines two steps taken from different proofs in Raynaud, Séminaire Bourbaki 286
(`raynaud-1965-bourbaki-286-euler-poincare`), §4, printed pp. 133–134:

- The proof of Lemme 1 (printed p. 134) gives the vanishing of the higher direct images. Lemme 1
  concerns a constructible `ℓ`-torsion sheaf `A'` on the normalization `C'` of a curve `C` in a
  finite separable extension `K'` of the function field `K` of `C`, with `f : C' → C`. Its proof
  says that `R^q f_* A' = 0` for `q > 0` because `f` is finite.
- The proof of Lemme 2 (printed p. 134) gives the induced generic fibre. Lemme 2 assumes that
  `K' / K` is Galois with group `G` and that `A'` is a constant finite sheaf killed by `ℓ`, on
  which `R = 𝔽_ℓ[G]` acts. The action of `G` on `A'` is compatible with its action on `C'`. For
  `A = f_* A'`, the proof describes the restriction `A_η` of `A` to the generic point `η` of `C`.
  `A_η` is defined by the induced `(G, R)`-bimodule `A_η̄ = Hom(G, M')`, where `M' = A'_η̄'` is
  the stalk of `A'` at a geometric generic point of `C'`. `G` acts on it by right translation,
  `(g·u)(h) = u(hg)`. The description concerns only the generic restriction of `A`, not the
  stalks of `A` at the branch points of `f`.

The theorem here is an `ℓ`-adic generalization of the second step. It allows an arbitrary finite
separable extension `K(Y) / K(X)` and an arbitrary lisse `𝓗^i(K)|_V`, and induces along the
inclusion `galoisTransportHom τ hτ` of absolute Galois groups. Raynaud's text does not state it in
this form. The proof below derives it from the adjunction `g^* ⊣ g_*` on the generic fibre
(`Langlands.Correspondence.Laumon.FieldPushforwardMonodromy`).

## Proof

Write `𝓕 = 𝓗^i(f_! K)` and `𝓖 = 𝓗^i(K)`, `η_X : Spec K(X) → X` and `η_Y : Spec K(Y) → Y` for the
morphisms from the stalks at the generic points, and `g = Spec(f^♯) : Spec K(Y) → Spec K(X)` for
the morphism of function fields (`Scheme.Hom.functionFieldMap`), with `K(Y)` a `K(X)`-algebra
through `f^♯` (finite, weil-conjectures's `Scheme.Hom.finiteDimensional_functionField`, and
separable by hypothesis). `genericMonodromy X U ℓ ⟨𝓕|_U, hU⟩` is by definition the monodromy of
the pullback of `𝓕|_U` along the generic point `curveGenericPoint X U` of `U`, and likewise for
`𝓖` (`Langlands.Correspondence.Laumon.BoundaryMonodromy`). The proof constructs an isomorphism
of `ℓ`-adic sheaves on `Spec K(X)` between that pullback of `𝓕|_U` and `g_*` of the pullback of
`𝓖|_V`, as the composite of:

1. the pullback of `𝓕|_U` along the generic point of `U` is `η_X^* 𝓕`
   (`adicUpperStarComp`, `adicUpperStarCongr` and `curveGenericPoint_ι`,
   `Langlands.Correspondence.Laumon.LocalTermsSwan`);
2. `𝓕 ≅ f_* 𝓖` (`curveCohomologySheafFiniteLowerShriekIso`,
   `Langlands.Correspondence.Laumon.FiniteLowerShriekCohomologySheaf`);
3. `η_X^* f_* 𝓖 ≅ g_* η_Y^* 𝓖` (`genericFibreLowerStarIso`,
   `Langlands.Correspondence.Laumon.FiniteGenericFibre`);
4. `η_Y^* 𝓖` is the pullback of `𝓖|_V` along the generic point of `V`, as in step 1.

The monodromy functor carries this isomorphism of lisse sheaves to an equivalence between the
generic monodromy of `𝓕|_U` and the monodromy of `g_*` of the pullback of `𝓖|_V`
(`lisseLowerStar`), and `nonempty_equiv_fieldMonodromyRepresentation_lisseLowerStar`
(`Langlands.Correspondence.Laumon.FieldPushforwardMonodromy`) identifies the latter with the
induced representation of the generic monodromy of `𝓖|_V`. The theorem depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`.
