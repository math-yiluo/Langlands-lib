# Transport of the bijectivity of a functor on a set of morphisms

The module `Langlands.CategoryTheory.MapBijectivity` collects elementary lemmas about the
bijectivity of the map `F.map : (A ⟶ B) → (F A ⟶ F B)` induced by a functor `F` on one set of
morphisms, and of post-composition maps `c ↦ c ≫ φ`. They are used to move a bijectivity
statement from one category to another along equivalences, commuting squares of functors,
shifts and adjunctions. All of them are standard category theory; the proofs compose the
bijections `Iso.homCongr`, `Adjunction.homEquiv` and the bijections of fully faithful functors.

## Declarations

- `Langlands.CategoryTheory.bijective_map_iff_of_iso`: for isomorphisms `A ≅ A'` and `B ≅ B'`,
  `F.map` is bijective on `Hom(A, B)` if and only if it is bijective on `Hom(A', B')`.
- `Langlands.CategoryTheory.bijective_map_iff_of_natIso`: for a natural isomorphism `F ≅ G`,
  `F.map` is bijective on `Hom(A, B)` if and only if `G.map` is.
- `Langlands.CategoryTheory.bijective_map_iff_of_square`: given functors `F : C ⥤ D`,
  `G : C' ⥤ D'`, `H : C ⥤ C'`, `H' : D ⥤ D'` and `e : F ⋙ H' ≅ H ⋙ G`, if `H` is bijective on
  `Hom(A, B)` and `H'` on `Hom(F A, F B)`, then `F` is bijective on `Hom(A, B)` if and only if `G`
  is bijective on `Hom(H A, H B)`.
- `Langlands.CategoryTheory.bijective_map_shift_iff`: for an additive group `A` acting by shifts
  and a functor `F` commuting with them, `F` is bijective on `Hom(X⟦n⟧, Y⟦n⟧)` if and only if it is
  bijective on `Hom(X, Y)`.
- `Langlands.CategoryTheory.bijective_map_shift_left_iff`: for `ℤ`-shifts, `F` is bijective on
  `Hom(X⟦n⟧, Y)` if and only if it is bijective on `Hom(X, Y⟦-n⟧)`.
- `Langlands.CategoryTheory.bijective_comp_iff_of_adjunction`: for an adjunction `L ⊣ R` and
  `φ : W₁ ⟶ W₂`, post-composition with `φ` is bijective on `Hom(L X, W₁)` if and only if
  post-composition with `R φ` is bijective on `Hom(X, R W₁)`.
- `Langlands.CategoryTheory.bijective_comp_shift_iff`: post-composition with `φ⟦n⟧` is bijective
  on `Hom(X, W₁⟦n⟧)` if and only if post-composition with `φ` is bijective on `Hom(X⟦-n⟧, W₁)`.
- `Langlands.CategoryTheory.bijective_comp_homEquiv_iff`: let `L_U ⊣ R_U`, `L_a ⊣ R_a` and
  `L_F ⊣ R_F` be adjunctions and `L_Z`, `L_s` functors with isomorphisms `α : L_U ≅ L_Z ⋙ L_a` and
  `β : L_F ≅ L_Z ⋙ L_s`. For an object `K`, let `h : L_Z (R_U K) ⟶ R_a K` be adjoint to
  `α⁻¹ ≫ ε_K : L_a (L_Z (R_U K)) ⟶ K` and let `φ : R_U K ⟶ R_F (L_s (R_a K))` be adjoint to
  `β ≫ L_s h`. Then for every object `Q`, post-composition with `φ` is bijective on
  `Hom(Q, R_U K)` if and only if `L_s` is bijective on `Hom(L_Z Q, R_a K)`.

## Proofs

The first two lemmas compare `F.map` with its conjugate by the bijections
`Iso.homCongr eA eB` and `Iso.homCongr (F.mapIso eA) (F.mapIso eB)` (respectively by
`Iso.homCongr (e.app A) (e.app B)`), using functoriality (respectively naturality of `e`).

For the square, naturality of `e.hom` gives
`H'.map ∘ F.map = (homCongr (e.app A)⁻¹ (e.app B)⁻¹) ∘ G.map ∘ H.map` on `Hom(A, B)`; since
`H.map`, `H'.map` and the conjugation are bijective, `F.map` is bijective exactly when `G.map` is
(`Function.Bijective.of_comp_iff`, `Function.Bijective.of_comp_iff'`).

`bijective_map_shift_iff` is the square lemma for the square `F ⋙ shift ≅ shift ⋙ F` given by
`F.commShiftIso n`, the shift functors being fully faithful (they are equivalences for a group of
shifts). `bijective_map_shift_left_iff` replaces `Y` by `(Y⟦-n⟧)⟦n⟧` through
`shiftFunctorCompIsoId` and applies it.

`bijective_comp_iff_of_adjunction` uses naturality of `adj.homEquiv` in the second variable:
`(c ↦ c ≫ R φ) ∘ homEquiv = homEquiv ∘ (c ↦ c ≫ φ)`. `bijective_comp_shift_iff` is this lemma
for the adjunction of the shift equivalence `shiftEquiv' C (-n) n`.

For `bijective_comp_homEquiv_iff`, put
`Ψ : Hom(Q, R_U K) ≃ Hom(L_Z Q, R_a K)`, `c ↦ adj_a.homEquiv (α⁻¹_Q ≫ adj_U.homEquiv⁻¹ c)`.
Naturality of `α⁻¹` and of the adjunction bijections give `Ψ c = L_Z c ≫ h`. With
`χ : Hom(L_s L_Z Q, L_s R_a K) ≃ Hom(Q, R_F L_s R_a K)`, precomposition with `β_Q` followed by
`adj_F.homEquiv`, naturality of `β` and of `adj_F.homEquiv` give
`c ≫ φ = χ (L_s (Ψ c))`. As `χ` and `Ψ` are bijections, post-composition with `φ` is bijective
exactly when `L_s.map` is bijective on `Hom(L_Z Q, R_a K)`.
