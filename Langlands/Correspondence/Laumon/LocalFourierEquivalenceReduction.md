# Reduction of the local Fourier equivalence onto slopes `< 1`

Module `Langlands.Correspondence.Laumon.LocalFourierEquivalenceReduction`.
`localFourierEquivalenceReduction` proves `LocalFourierEquivalenceReductionStatement`:

`LocalFourierLeftCompositionStatement → LocalFourierExchangedCompositionStatement →`
`LocalFourierSlopeLessThanOneStatement → LocalFourierReflectionTateInvarianceStatement →`
`LocalFourierEquivalenceStatement`,

in the universe `u` of the finite field. The conclusion is Laumon's Théorème (2.4.3)(i) c) with
(ii) b), p. 163, in the form of the module `LocalFourierInverse`: an equivalence `e` from the
arithmetic lisse sheaves at the origin onto `LocalFourierSlopeLisse` whose functor lifts
\(\mathcal F^{(0,\infty')}\), with inverse \(W \mapsto a^*G(W)(1)\) for a lift `G` of
\(\mathcal F^{(\infty',0)}\), preserving and reflecting irreducibility of the monodromy. Only the
full faithfulness clauses of `LocalFourierReflectionTateInvarianceStatement` are used.
[Laumon 1987, (2.4.3), p. 163, and (2.5.6), p. 169](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Simple objects

- `simple_obj_of_full_faithful_essSurj`: a full, faithful and essentially surjective functor
  between categories with zero morphisms sends simple objects to simple objects. A monomorphism
  `f : Y ⟶ F X` is, up to the isomorphism `F.objObjPreimageIso Y`, the image of a monomorphism
  `g` into `X`; `f` is an isomorphism exactly when `g` is, and is zero exactly when `g` is.
- `simple_iff_simple_functor_obj`: an equivalence preserves and reflects simple objects (apply
  the previous lemma to the functor and to its inverse, and transport along the unit).
- `endSlopeDim_le_of_injective` and `endLisseSlopesLessThanOne_of_injective`: a morphism of lisse
  sheaves with injective stalk map does not increase slope dimensions, so the lisse sheaves with
  all slopes `< 1` are closed under such morphisms.
- `mono_hom_of_mono_slopeLisse`: a monomorphism of `LocalFourierSlopeLisse` is a monomorphism of
  lisse sheaves. The kernel of its stalk map is the stalk of a lisse subsheaf
  (`exists_fieldLisseSubsheaf`), which has slopes `< 1` and is killed by the monomorphism, hence
  is zero.
- `simple_slopeLisse_iff`: an object of `LocalFourierSlopeLisse` is simple there exactly when it
  is a simple lisse sheaf.

## The argument

Let `F₁`, `G₁` be the lifts of the left composition and `F₂`, `G₂` those of the exchanged
composition, `RT₀` and `RT∞'` the corrections \(W \mapsto a^*W(1)\) at the origin and at the dual
infinity.

1. By the slope bound and the uniqueness of the identifications
   (`IsLocalFourierStalkIdentification.equiv`, `endSlopeDim_of_equiv`), every `F₁ V` has slopes
   `< 1`; `Ψ` is `F₁` corestricted to `LocalFourierSlopeLisse`.
2. `Ψ ⋙ G₂` and `F₁ ⋙ G₁` lift \(\mathcal F^{(\infty',0)}\) on the same inputs, so they are
   isomorphic (`IsLocalFourierLisseLift.nonempty_iso_of_eq`). With the left composition this
   gives `Ψ ⋙ Φ ≅ 𝟭` for `Φ = G₂ ⋙ RT₀`.
3. `F₁` is faithful by the left composition, `F₂ ≅ F₁` by uniqueness of lifts, and `RT∞'` is
   faithful, so the exchanged composition `G₂ ⋙ (F₂ ⋙ RT∞') ≅ ι` makes `G₂` faithful and full
   (`Functor.Faithful.of_comp_iso`, `Functor.Full.of_comp_faithful_iso`). With `RT₀` full and
   faithful, `Φ` is full and faithful, and it is essentially surjective by step 2. So `Φ` is an
   equivalence, and `e` is the inverse equivalence; its inverse functor is `Φ = G₂ ⋙ RT₀`.
4. `e.functor` is isomorphic to `Ψ` (from `Ψ ⋙ Φ ≅ 𝟭` and the unit of `Φ`), and
   `Ψ ⋙ ι = F₁` is a lift of \(\mathcal F^{(0,\infty')}\); `IsLocalFourierLisseLift.ofIso`
   transfers the lift to `e.functor ⋙ ι`.
5. Irreducibility: the monodromy of a lisse sheaf is irreducible exactly when the sheaf is simple
   (`simple_iff_isIrreducible_fieldMonodromy`), simplicity is preserved and reflected by `e`, and
   `simple_slopeLisse_iff` compares simplicity in `LocalFourierSlopeLisse` with simplicity as a
   lisse sheaf.

The page of the module `LocalFourierInverse` suggests commuting \(\mathcal F^{(0,\infty')}\) with
the reflection and the Tate line to express both compositions through the same quasi-inverse.
The argument here does not use those commutations: the quasi-inverse is `Φ` itself, and the left
composition, uniqueness of lifts and full faithfulness of the corrections suffice.
