# Pasting and factorization of derived base change

Module `Langlands.Correspondence.Laumon.DerivedBaseChangePasting`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.Correspondence.Laumon.DerivedPullbackCoherence`,
`Langlands.Tactic.AbstractDefinitionalEquality` and weil-conjectures' `SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.SmoothPadicAlgCl`,
`SixFunctors.ProEtale.ModuleObject.Derived.BaseChangePaste` and
`TraceFormula.Specialization.ExchangeOnProper`. The coefficients are an arbitrary commutative
condensed ring `Λ`. For a commutative square `s` of schemes, `baseChangeMap Λ s` is
weil-conjectures' derived base change map `Lg^* Rp_* ⟶ Rp'_* Lg'^*`.

## Statements

- `baseChangeMap_app_paste`. Let `s₁` be a square of `p` along `g` with top edge `u₁`, `s₂` a
  square of `p'` along `h` with top edge `u₂`, and `s` a square of `p` along `h ≫ g` with top
  edge `u₂ ≫ u₁`. Then the pullback compositor of `h, g` at `Rp_* K`, followed by `Lh^*` of the
  base change map of `s₁` and the base change map of `s₂`, equals the base change map of `s`
  followed by `Rp''_*` of the pullback compositor of `u₂, u₁`. This is horizontal pasting of
  base change maps.
- `baseChangeMap_app_paste_hom_of_eq`. The same pasting when the outer edges are only given up to
  equalities `u₂ ≫ u₁ = v` and `h ≫ g = b`, with the compositors `leftDerivedUpperStarCompOfEq`.
- `leftDerivedUpperStarCompOfEq_id_comp_app`. For `v : X ⟶ Y`, the pullback compositor of
  `𝟙 ≫ v = v` followed by the pullback unitor of `X` at `Lv^* K` is the identity.
- `closedBaseChange_app_eq_compositor_counit`. For `g ≫ h = q`, weil-conjectures'
  `closedBaseChange Λ w : Lh^* Rq_* ⟶ Rg_*` is, at `N`, the composite of
  `Lh^*` of the `eqToHom` along `q = g ≫ h`, from `Lh^* Rq_* N` to `Lh^* R(g ≫ h)_* N`;
  `Lh^*` of the inverse direct-image compositor `R(g ≫ h)_* ≅ Rh_* Rg_*`, to
  `Lh^* Rh_* Rg_* N`; and the counit of `Lh^* ⊣ Rh_*` at `Rg_* N`.
- `closedBaseChange_eq_comp`. For `w : g ≫ h = hg` and the square `t` given by `(𝟙, g, hg, h)`,
  `closedBaseChange Λ w` is the base change map of `t` followed by the whiskered pullback unitor
  and the left unitor. This holds by definition.
- `baseChangeMap_app_through_factorization`. Let `s₁` be a square of `p` along `g` with top edge
  `u₁` and `s₂` a square of `p'` along `d` with top edge `u₂` and left edge `c`. Let `s` be a
  square of `p` along `b` with top edge `u₂ ≫ u₁` and left edge `q`. Assume a factorization
  `c ≫ e = q` and `e ≫ b = d ≫ g`. Then the two-step base change `Ld^*(bc s₁) ≫ bc s₂` equals
  the composite of the pullback compositors, `Le^*(bc s)`, `closedBaseChange` of `c ≫ e = q`,
  and `Rc_*` of the compositor of `u₂ ≫ u₁`.

## Proofs

The derived categories make direct rewriting expensive: Lean's kernel may unfold the derived
functors when it compares a composite functor applied to an object with the iterated
application. The scheme statements are therefore obtained from abstract category-theory lemmas
(private in this module) whose arguments are the derived functors, compositors and base change
maps, and the final application is checked by `Langlands.Tactic.applyWithOpaque` with these
constants held opaque.

`baseChangeMap_app_paste`. A private lemma (`baseChange_app_paste_of_eq_exchangeRight`) states
horizontal pasting for transformations equal to `Adjunction.exchangeRight` of square
comparisons; it follows from `Adjunction.exchangeRight_app_paste`. It is applied with
weil-conjectures' `baseChangeMap_eq_exchangeRight` for the three squares and the pasting of
pullback comparisons `pullbackSquareComparison_paste` (module `BaseChangePaste`).

`baseChangeMap_app_paste_hom_of_eq`. Substitute `v` and `b`, unfold `leftDerivedUpperStarCompOfEq`
and apply `baseChangeMap_app_paste`.

`leftDerivedUpperStarCompOfEq_id_comp_app`. Write the compositor of an equality as `eqToHom`
composed with the compositor (`leftDerivedUpperStarCompOfEq_hom_app_eqToHom`) and use the left
unit law `leftDerivedUpperStarComp_id_left_app`.

`closedBaseChange_app_eq_compositor_counit`. After substituting `q`, compare the adjoint
transposes under `Lg^* ⊣ Rg_*` (private lemma `eq_map_comp_counit_of_mate`). The transpose of
`closedBaseChange` is given by `map_closedBaseChange_app_comp_counit`. The direct-image
compositor is the conjugate of the pullback compositor (`CondensedRing.rightDerivedLowerStarComp`),
so `conjugateEquiv_counit` for the composite adjunction computes the transpose of the right-hand
side.

`closedBaseChange_eq_comp`. By `rfl` from the definition of `closedBaseChange`.

`baseChangeMap_app_through_factorization`. Paste `s₁` and `s₂` into a square `o` of `p` along
`d ≫ g` (`baseChangeMap_app_paste`). This pasting equation factors through the base change map
of `o` followed by `Rc_*` of the pullback compositor `L(u₂ ≫ u₁)^* K ⟶ Lu₂^* Lu₁^* K`, which is
the final factor in the displayed theorem. Paste `s` with the square `t` given by `(𝟙, c, q, e)`
into the same square `o` (`baseChangeMap_app_paste_hom_of_eq`). This pasting equation factors
through the base change map of `o` followed by `Rc_*` of the pullback compositor
`L(u₂ ≫ u₁)^* K ⟶ L(𝟙)^* L(u₂ ≫ u₁)^* K` for `𝟙 ≫ (u₂ ≫ u₁) = u₂ ≫ u₁`. That compositor cancels
against the pullback unitor (`leftDerivedUpperStarCompOfEq_id_comp_app`), and the component of
`closedBaseChange` is read off from `closedBaseChange_eq_comp` (private lemma
`app_eq_of_eq_comp`). A private lemma
(`through_factorization_aux`) does the remaining formal computation in an arbitrary category.
