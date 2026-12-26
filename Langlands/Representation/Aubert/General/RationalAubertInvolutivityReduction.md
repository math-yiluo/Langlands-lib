# Natural involutivity of the connected Aubert functor and the contragredient

The module `Langlands.Representation.Aubert.General.RationalAubertInvolutivityReduction`
proves

`Langlands.Aubert.General.RationalPointFamily.rationalAubertFunctorInvolutivity_iff_contragredientCommutation :
  RationalAubertFunctorInvolutivityStatement.{u, v} ↔
    RationalAubertContragredientNaturalCommutationStatement.{u, v}`.

The left side is the natural involutivity `ι ⋙ D ⋙ D ≅ ι` of the connected Aubert
functor `D = rationalAubertFunctor` on finite-length representations (module
`Langlands.Representation.Aubert.General.RationalAubertOppositeInduction`); the right
side is the natural isomorphism `D(X^∨) ≅ (D X)^∨` on finite-length representations
(module `Langlands.Representation.Aubert.General.RationalAubertContragredientNaturality`).
In Cheng–Kaletha, arXiv:2607.10660v1, Proposition 2.5.4, these are items (1) and (4).
The module proves neither side; it proves that each implies the other, with no
further hypothesis.

## The categorical lemmas

Let `C` be a category, `D : C ⥤ C` and `e : C ≌ Cᵒᵖ`, and suppose
`a : D ⋙ e.functor ⊣ D.op ⋙ e.inverse`. In the application `e.inverse` is the
contragredient `V` and `e.functor = V.rightOp`, so this is the right self-adjointness
of `X ↦ (D X)^∨`.

- `adjunctionOfDualSelfAdjunction` composes `a` with `e.symm.toAdjunction`
  (`e.inverse ⊣ e.functor`) by `Adjunction.comp`, and replaces the left adjoint
  `(D ⋙ e.functor) ⋙ e.inverse` by `D` along the unit isomorphism of `e`
  (`Adjunction.ofNatIsoLeft`). This gives `D ⊣ e.functor ⋙ D.op ⋙ e.inverse`.
- `invIsoOfDualSelfAdjunction`: if `D` is an equivalence, then `D ⊣ D.inv` as well,
  and uniqueness of right adjoints (`Adjunction.rightAdjointUniq`) gives
  `e.functor ⋙ D.op ⋙ e.inverse ≅ D.inv`, that is, `D⁻¹ ≅ V D V`.
- `involutive_of_dualSelfAdjunction`: from `c : e.inverse ⋙ D ≅ D.op ⋙ e.inverse`,
  whiskering `c⁻¹` by `e.functor` and using the unit isomorphism of `e` gives
  `e.functor ⋙ D.op ⋙ e.inverse ≅ D`, hence `D ≅ D.inv`, and whiskering by `D` and
  the unit isomorphism `𝟭 ≅ D ⋙ D.inv` gives `D ⋙ D ≅ 𝟭`.
- `commutation_of_dualSelfAdjunction`: from `d : D ⋙ D ≅ 𝟭`, first
  `D.inv ≅ (D ⋙ D) ⋙ D.inv ≅ D ⋙ (D ⋙ D.inv) ≅ D`, hence
  `e.functor ⋙ D.op ⋙ e.inverse ≅ D`; whiskering on the left by `e.inverse` and
  using the counit isomorphism `e.inverse ⋙ e.functor ≅ 𝟭` gives
  `D.op ⋙ e.inverse ≅ e.inverse ⋙ D`.

Two lemmas in the namespace `Langlands.SmoothRep` pass between the ambient form and the
full-subcategory form. For `F` preserving finite length, with
`finiteLengthAction F hF` its restriction to finite-length representations:

- `nonempty_finiteLengthAction_comp_iso_iff`: an isomorphism
  `finiteLengthAction F hF ⋙ finiteLengthAction F hF ≅ 𝟭` exists if and only if
  `ι ⋙ F ⋙ F ≅ ι` does;
- `nonempty_finiteLengthContragredient_comp_iso_iff`: an isomorphism
  `finiteLengthContragredient hc ⋙ finiteLengthAction F hF ≅
   (finiteLengthAction F hF).op ⋙ finiteLengthContragredient hc` exists if and only
  if `ι.op ⋙ contragredientFunctor ⋙ F ≅ ι.op ⋙ F.op ⋙ contragredientFunctor` does.

In each, one direction whiskers by `ι` (the two sides agree with the ambient
functors by definition of `ObjectProperty.lift`), and the other takes the preimage
under whiskering by `ι`, which is fully faithful (`Functor.FullyFaithful.whiskeringRight`
applied to `ObjectProperty.fullyFaithfulι`). They are stated for an abstract `F`, so
that these definitional unfoldings never unfold the Aubert functor itself.

## The rational case

Both directions fix the data `k, G, hG, T, i, ν, hi, hν` and install the canonical
`pointTopology` and the instances of the two statements. They use:

- `A = rationalAubertAction hG i ν hi hν`, the restriction
  `finiteLengthAction D hD` of `D` to finite-length representations, with
  `hD = rationalAubertFunctor_preservesFiniteLength hG i ν hi hν`;
- `rationalAubertAction_isEquivalence hG i ν hi hν rationalAubertExact`
  (modules `RationalAubertEquivalence` and `RationalAubertExactProof`): `A` is an
  equivalence;
- `e = rationalFiniteLengthContragredientEquivalence hG`, whose inverse is
  `rationalFiniteLengthContragredient hG`, the contragredient
  `finiteLengthContragredient (rationalPointsContragredientFiniteLength k G hG)`, and
  whose functor is its `rightOp`;
- `rationalAubertDualAdjunction hG i ν hi hν`, of type `H.rightOp ⊣ H` for
  `H = A.op ⋙ rationalFiniteLengthContragredient hG`, which is
  `A ⋙ e.functor ⊣ A.op ⋙ e.inverse` by definition.

Involutivity to commutation: `nonempty_finiteLengthAction_comp_iso_iff` turns the
involutivity at the given data into `A ⋙ A ≅ 𝟭`,
`commutation_of_dualSelfAdjunction` gives `e.inverse ⋙ A ≅ A.op ⋙ e.inverse`, and
`nonempty_finiteLengthContragredient_comp_iso_iff` turns it into the commutation.

Commutation to involutivity: the same two lemmas in the other direction, with
`involutive_of_dualSelfAdjunction` in the middle.
