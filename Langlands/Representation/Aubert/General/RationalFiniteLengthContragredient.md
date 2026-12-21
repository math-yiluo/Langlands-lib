# The smooth contragredient on finite-length representations

Module: `Langlands.Representation.Aubert.General.RationalFiniteLengthContragredient`.

## Mathematical content

Let `H` be a topological group and let `𝒞_H` be the full subcategory of finite-length
complex smooth representations of `H` (`Langlands.SmoothRep.finiteLengthProperty H`).
If the smooth contragredient `A ↦ A∨` takes finite-length representations to
finite-length representations, it restricts to a contravariant functor
`V : 𝒞_Hᵒᵖ ⥤ 𝒞_H`. If moreover compact open subgroups of `H` are cofinal at the
identity and every finite-length representation is admissible, bidual evaluation
`A → A∨∨` is an isomorphism on `𝒞_H` (bijectivity for admissible representations is
`SmoothRep.smoothBidual_bijective`), naturally in `A`; then `V` is an anti-equivalence of
`𝒞_H` with itself, with inverse `V` read on the opposite side.

For a connected reductive group `G` over a nonarchimedean local field `k`, both
hypotheses hold for `G(k) = RationalPoint k G.X` with its point topology: finite length
implies admissible (Renard, *Représentations des groupes réductifs p-adiques*, VI.6.3;
`rationalPointsFiniteLengthAdmissible`), compact open subgroups are cofinal
(`Plancherel.rationalPoint_compactOpenCofinal`), and the contragredient preserves finite
length (`rationalPointsContragredientFiniteLength`). The module specializes the
construction to this case.

## Declarations

Namespace `Langlands.SmoothRep`, for `H` with `[Group H] [TopologicalSpace H]
[IsTopologicalGroup H]`:

- `finiteLengthContragredient hc : (finiteLengthProperty H).FullSubcategoryᵒᵖ ⥤
  (finiteLengthProperty H).FullSubcategory`, for
  `hc : Aubert.General.ContragredientPreservesFiniteLength H`: the lift of
  `(finiteLengthProperty H).ι.op ⋙ contragredientFunctor`. The lemmas
  `finiteLengthContragredient_obj_obj` and `finiteLengthContragredient_map_hom` say that
  it acts by `A ↦ A.contragredient` and `f ↦ contragredientHom f` (both `rfl`).
- `bidualIso_hom`: the isomorphism `bidualIso hG A hA` of an admissible representation
  with its smooth bidual has underlying morphism `bidualHom A`.
- `finiteLengthBidualIso hc hcof ha : 𝟭 _ ≅ (finiteLengthContragredient hc).rightOp ⋙
  finiteLengthContragredient hc`, for `hcof : CompactOpenCofinal H` and
  `ha : ∀ A, A.HasFiniteLength → A.IsAdmissible`, with components `bidualIso`;
  `finiteLengthBidualIso_hom_app_hom` identifies its components with `bidualHom`.
  Naturality is `bidualHom_naturality`.
- `finiteLengthContragredientEquivalence hc hcof ha :
  (finiteLengthProperty H).FullSubcategory ≌ (finiteLengthProperty H).FullSubcategoryᵒᵖ`,
  built by `CategoryTheory.Equivalence.mk` from `finiteLengthBidualIso` and its
  opposite. Its functor is `(finiteLengthContragredient hc).rightOp` and its inverse is
  `finiteLengthContragredient hc`, by `rfl`
  (`finiteLengthContragredientEquivalence_functor`, `_inverse`). Its unit is
  `finiteLengthBidualIso` adjusted by `Equivalence.mk` to satisfy the triangle
  identities.

Namespace `Langlands.Aubert.General.RationalPointFamily`, for `G` connected reductive over
a nonarchimedean local field `k` (`hG : IsConnectedReductive G`), `G(k)` carrying
`pointTopology`:

- `rationalFiniteLengthContragredient.{u, uV} hG`: `finiteLengthContragredient` with
  `hc := rationalPointsContragredientFiniteLength k G hG`. The topological-group
  structure used is `rationalPoint_isTopologicalGroup k G`. Being a topological group is
  a proposition, so a contragredient formed with any other such instance, for example
  the one from `Plancherel.rationalPoints_nonarchimedeanGroup G`, is the same functor up
  to definitional equality.
- `rationalFiniteLengthContragredientEquivalence.{u, uV} hG`:
  `finiteLengthContragredientEquivalence` with `hcof := Plancherel.rationalPoint_compactOpenCofinal k G`
  and `ha := rationalPointsFiniteLengthAdmissible k G hG`. Its inverse is
  `rationalFiniteLengthContragredient hG` and its functor is the `rightOp` of it, by
  `rfl` (`rationalFiniteLengthContragredientEquivalence_inverse`, `_functor`).

## Use

An anti-equivalence `e : 𝒞 ≌ 𝒞ᵒᵖ` with `e.inverse = V` gives the adjunction
`e.symm.toAdjunction : V ⊣ V.rightOp`. Composed with a self-adjunction of a functor of
the form `D.op ⋙ V`, it exhibits `V.rightOp ⋙ D.op ⋙ V` as a right adjoint of `D`.
