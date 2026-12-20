# Duality of induction from duality of its left adjoint

This module holds the category theory behind a standard way to prove that a duality
commutes with parabolic induction. Here the duality is the Aubert involution
`D`, and the induction functors are `i_P` and `i_{P̄}` (Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv 2410.13504 v3, Theorem B.2.3(5), p. 159). If `D` is an
involution, then normalized parabolic induction is right adjoint to normalized
Jacquet restriction (Frobenius reciprocity), and an isomorphism of left adjoints
`D_G ⋙ r_P ≅ r_{P̄} ⋙ D_M` gives an isomorphism of right adjoints
`i_P ⋙ D_G ≅ D_M ⋙ i_{P̄}`. In diagrammatic order, `F ⋙ G` means "first `F`, then
`G`", so `i_P ⋙ D_G` sends `σ` to `D_G(i_P σ)`. For comparison, Bernstein and
Rumelhart, *Representations of p-adic groups* (1992), §IV, Theorem 31 (p. 100),
lists both kinds of compatibility for cohomological duality: (4) with induction,
taken from the opposite parabolic, and (5) with Jacquet restriction. The module
contains no representation theory: all statements hold for arbitrary categories
and functors.

## Declarations

- `involutionEquivalence D e`: for an endofunctor `D : C ⥤ C` and an isomorphism
  `e : D ⋙ D ≅ 𝟭 C`, the autoequivalence of `C` whose functor and inverse are both
  `D` (Mathlib's `Equivalence.mk`, which adjusts the unit so that the triangle
  identities hold). `involutionEquivalence_functor` and
  `involutionEquivalence_inverse` record that both are `D`, by definition.

- `inductionIsoOfJacquetIso EG EM adj adj' J`: for adjunctions `adj : R ⊣ I` and
  `adj' : R' ⊣ I'` between `C` and `M`, autoequivalences `EG` of `C` and `EM` of
  `M`, and an isomorphism `J : EG.inverse ⋙ R ≅ R' ⋙ EM.inverse`, an isomorphism
  `I ⋙ EG.functor ≅ EM.functor ⋙ I'`. Composing adjunctions gives
  `EG.inverse ⋙ R ⊣ I ⋙ EG.functor` and `R' ⋙ EM.inverse ⊣ EM.functor ⋙ I'`.
  Transporting the second along `J` gives two right adjoints of the same functor,
  and Mathlib's `Adjunction.rightAdjointUniq` identifies them.

- `inductionIsoOfInvolution DG DM eG eM adj adj' J`: the same with
  `EG = involutionEquivalence DG eG` and `EM = involutionEquivalence DM eM`, so
  that `J : DG ⋙ R ≅ R' ⋙ DM` gives `I ⋙ DG ≅ DM ⋙ I'`.

- `isoOfCompιIso P e`: an isomorphism `F ≅ G` of functors into the full subcategory
  of an object property `P`, from an isomorphism `F ⋙ P.ι ≅ G ⋙ P.ι`. The
  inclusion is fully faithful, hence so is postcomposition with it.

- `inductionIsoOfInvolutionOn PC PM DG DM adj adj' … eG eM J`: the version needed
  for representations of finite length. Here `PC` and `PM` are object properties of
  `C` and `M`, preserved by `R`, `R'`, `I`, `I'`, `DG` and `DM`. The adjunctions
  are given on the whole categories, while the involutions
  `eG : PC.ι ⋙ DG ⋙ DG ≅ PC.ι`, `eM : PM.ι ⋙ DM ⋙ DM ≅ PM.ι` and the comparison
  `J : PC.ι ⋙ DG ⋙ R ≅ PC.ι ⋙ R' ⋙ DM` are only required on the subcategories.
  The result is `PM.ι ⋙ I ⋙ DG ≅ PM.ι ⋙ DM ⋙ I'`. The proof lifts all six
  functors to the full subcategories (`ObjectProperty.lift`) and restricts the
  adjunctions with Mathlib's `Adjunction.restrictFullyFaithful`. It turns the
  given isomorphisms into isomorphisms of lifted functors with `isoOfCompιIso`,
  applies `inductionIsoOfInvolution` there, and composes with the inclusion.

## Use

For the Aubert involution, take `C` and `M` to be smooth representations of `G`
and of a Levi factor `M`, `PC`, `PM` finite length, `R = r_P`, `I = i_P`,
`R' = r_{P̄}` and `I' = i_{P̄}`. The inputs are then Frobenius reciprocity for both
parabolics, finite-length preservation by the four functors and by both
involutions, natural involutivity of the Aubert functors on finite length, and the
Jacquet compatibility `r_P(D_G π) ≅ D_M(r_{P̄} π)`, natural in finite-length `π`.
The module itself proves none of these inputs.
