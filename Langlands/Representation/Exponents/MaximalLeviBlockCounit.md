# The evaluation counit of normalized parabolic induction

Module
`Langlands.Representation.Exponents.MaximalLeviBlockCounit`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

This module supports the proof of Renard, *Représentations des groupes réductifs p-adiques*
(2026), VII.1.3, Corollary (iii), printed pp.226–227 / PDF pp.232–233. There Renard uses the
adjunction morphism `β_τ : r_D i_P τ → τ` of the adjunction between `r_D` and `i_P` on the
blocks. That adjunction comes from Frobenius reciprocity (VI.1.2, Proposition, printed p.136
/ PDF p.142: `i_P` is right adjoint to `r_P`), whose counit is the evaluation map
`r_P i_P X → X`. The Library states and proves reciprocity as a bijection of Hom spaces
(`leviFrobeniusReciprocity`, module `LeviFrobeniusReciprocityProof`). That bijection is given by
an explicit formula: a map `F : π → i_P X'` goes to the map `r_P π → X'` sending the class of
`x` to `F(x)(1)`. This module extracts the counit from that bijection and proves the facts that
the fullness argument uses. Every result below is proved, and the only axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Setting

`F` is a nonarchimedean local field, and `G` is a group scheme over `Spec F` with
`[IsAffineHom G.X.hom]`. `G(F)` carries `RationalPointFamily.pointTopology` and is locally
compact and nonarchimedean. `hG : IsConnectedReductive G`. The represented parabolic is
`p : P ⟶ G`, with Levi `l : M ⟶ P`, unipotent radical `r : U ⟶ P` and
`hmul : IsIso (subgroupMultiplication l r)`. `M(F)` carries `leviPointTopology l hl`.
Representations of `M(F)` live in `SmoothRep.{0, u, max u v} ℂ (rationalPoints M)`. `i_P` is
`leviInductionFunctor` and `r_P` is `leviJacquetFunctor`, both at universes `.{u, max u v}`.

## Definitions and results

- `leviCounit hG p l r hp hl hr hmul X : r_P (i_P X) ⟶ X`. This is the image of the
  identity of `i_P X` under the reciprocity bijection of `leviFrobeniusReciprocity`, chosen
  with `Classical.choose`.
- `leviCounit_mk`: the counit is evaluation at `1`. The class `mk f` of
  `f ∈ i_P X` goes to `Induction.eval … f 1`. This is the formula of
  `leviFrobeniusReciprocity` applied to the identity map.
- `leviCounit_eq_of_mk ε hε`: a map `ε : r_P (i_P X) ⟶ X` with `ε (mk f) = f(1)` for all
  `f` equals `leviCounit X`. Proof: both maps agree on the classes `mk f`, which exhaust the
  Jacquet module (`Jacquet.Localization.mk_surjective`).
- `leviCounit_naturality`: for `g : X ⟶ X'`,
  `r_P (i_P g) ≫ leviCounit X' = leviCounit X ≫ g`. Proof: both sides send `mk f` to
  `g (f 1)`, by `leviCounit_mk` and the definition of `i_P g`. The `Jacquet.Localization.mk`
  classes span, by `Jacquet.Localization.mk_surjective`.
- `leviReciprocity_eq_jacquet_comp_counit`: every map `h : r_P π → X'` with
  `h (mk x) = F(x)(1)` for some `F : π ⟶ i_P X'` equals `r_P F ≫ leviCounit X'`. The proof
  checks this on classes `mk x`.
- `leviInduction_map_eq_of_counit`: if `F : i_P X ⟶ i_P X'` and `g : X ⟶ X'` satisfy
  `r_P F ≫ leviCounit X' = leviCounit X ≫ g`, then `F = i_P g`. Proof: by the previous
  lemma, the reciprocity bijection sends `F` and `i_P g` to the same map, and the bijection is
  injective.
- `leviInduction_full_of_factor C hC`: let `C` be a class of representations of `M(F)`. Suppose
  that for `X, X'` in `C`, every `h : r_P i_P X ⟶ X'` has the form `leviCounit X ≫ g`. Then
  `C.ι ⋙ i_P` is full. Proof: for `F : i_P X ⟶ i_P X'`, factor
  `h = r_P F ≫ leviCounit X'` as `leviCounit X ≫ g`. The previous lemma gives `F = i_P g`.
- `leviCounit_epi`, `leviCounit_surjective`: the counit is an epimorphism, hence surjective
  (`SmoothRep.epi_iff_surjective`). Proof: if `leviCounit X ≫ a = leviCounit X ≫ b`, then
  naturality gives `r_P (i_P a) ≫ leviCounit = leviCounit X ≫ b`. So `i_P a = i_P b` by the
  previous lemma, and `a = b` because `i_P` is faithful (the published
  `leviInductionFunctor_faithful`).

## Use

`leviInduction_full_of_factor` reduces fullness in VII.1.3 Corollary (iii) to a factorization
statement, which `MaximalLeviBlockFullness` proves on the twist block of `ρ`. `leviCounit_eq_of_mk`
and `leviCounit_surjective` supply the surjectivity part of the hypothesis `hε` of
`leviInduction_essSurj_of_blockInputs` (module `MaximalLeviBlockEssSurj`) and of
`maximalLeviBlock_essSurj` (module `MaximalLeviBlockAssembly`).
