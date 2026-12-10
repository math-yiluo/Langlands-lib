# Transport of the Frobenius operators along a morphism of geometric fibres

This module carries the Frobenius operators of systems of small étale module sheaves along
morphisms of schemes. It supplies the general steps for comparing the λ-adic Frobenius operators
of two geometric fibres of a scheme over a finite field (Deligne, *La conjecture de Weil II*,
§1.1.14). The proof of `LambdaAdicWeilSheaf.GeometricFibreIndependenceStatement` in
`Langlands.Geometry.LambdaAdicWeilSheafFibreIndependence` uses it.

## Conjugacy on scalar extensions of inverse limits

`exists_linearEquiv_conj_of_intertwines`: let `e : D ≅ E` be an isomorphism of `ℕᵒᵖ`-diagrams
of `𝒪`-modules and let `T`, `U` be endomorphisms with `T ≫ e.hom = e.hom ≫ U`. Then there is a
`K`-linear isomorphism `lambdaSpace K D ≃ₗ[K] lambdaSpace K E` that conjugates the scalar
extensions of `limMap T` and `limMap U`. The proof takes the scalar extension of the linear
equivalence `lim.mapIso e`. The relation follows from `lim.map (T ≫ e.hom) = lim.map (e.hom ≫ U)`
by functoriality of `lim` and of `LinearMap.baseChange`.

## Cohomological pullback along an isomorphism

`isIso_cohomologyPullback_app_of_iso`: for an isomorphism of schemes `e : Z ≅ X`, every
component `(cohomologyPullback e.hom R q).app F` is an isomorphism. The proof uses the Library
laws `cohomologyPullback_comp`, `cohomologyPullback_id` and the congruence of
`cohomologyPullback` along an equality of morphisms. With them the composite of the pullbacks
along `e.hom` and `e.inv` is the identity once it is followed by the comparison isomorphisms
`inverseImageComp`, `inverseImageCongr` and `inverseImageId`. This makes the pullback along
`e.hom` a split monomorphism. The same law for `e.symm` shows that the pullback along `e.hom`
at `e.inv^* (e.hom^* F)`, followed by an isomorphism, is a split epimorphism, so that pullback
is an epimorphism. Naturality of `cohomologyPullback` along the
isomorphism `e.inv^* (e.hom^* F) ≅ F` then shows it is an epimorphism at `F`. A split
monomorphism that is an epimorphism is an isomorphism.

## Cohomology operators

- `frobeniusOperator_comp_cohomologyPullback`: for `p : X' ⟶ X` with `F' ≫ p = p ≫ F`,
  cohomological pullback along `p` intertwines `frobeniusOperator i φ` with the Frobenius
  operator of `S ⋙ I[p]` for the pulled back structure `frobeniusCoefficientPullback hf φ`. This
  is the Library square law `cohomologyPullbackWithCoefficients_square` for the square
  `F' ≫ p = p ≫ F`, applied at each index. Its square comparison `squareInverseImageMap` is
  rewritten as the component of `inverseImageSquare`.
- `frobeniusOperator_naturality`: a map of systems `e : S ⟶ T` with
  `whiskerRight e I[F] ≫ ψ = φ ≫ e` intertwines `frobeniusOperator i φ` and
  `frobeniusOperator i ψ`. This follows from naturality of `cohomologyPullback`.
- `exists_frobeniusOperator_conj`: let `g : X' ≅ X` with `F' ≫ g.hom = g.hom ≫ F`, and let
  `Ψ : S ⋙ I[g.hom] ≅ S'` carry `frobeniusCoefficientPullback hf φ` to `φ'`. Then for every `i`
  the operators `frobeniusOperator i φ` and `frobeniusOperator i φ'` on the scalar extensions of
  the inverse limits are conjugate. The isomorphism of diagrams is cohomological pullback along
  `g.hom`, which is an isomorphism by `isIso_cohomologyPullback_app_of_iso`, followed by the
  image of `Ψ` under `cohomology X' 𝒪 i`. The two lemmas above give the intertwining relation,
  and `exists_linearEquiv_conj_of_intertwines` finishes.

## Local operators

- `localOperator_comp_pointCoefficientSectionsIso`: an isomorphism of systems `e : S ≅ T`
  compatible with the Frobenius structures `φ`, `ψ` and the correspondence maps `α`, `β`
  intertwines `localOperator φ α y hy` and `localOperator ψ β y hy` through
  `pointCoefficientSectionsIso e c₁ y`. The proof is a computation with the naturality of
  `inverseImageSquare` and `inverseImageComp`.
- `correspondenceCoefficient_id`: pulling back the identity correspondence map along `p` with
  the identity correspondence gives the identity.
- `exists_localOperator_conj`: let `p : X' ⟶ X` with `F' ≫ p = p ≫ F`, let `Ψ` be as above,
  let `e : Spec Ω' ≅ Spec Ω`, and let `y`, `y'` be points fixed by `F`, `F'` with
  `y' ≫ p = e.hom ≫ y`. Then the local operators of the identity correspondence at `y` and at
  `y'` are conjugate on the scalar extensions of the inverse limits of the stalks. The
  conjugating isomorphism of diagrams has three parts:
  1. the comparison of sections along `e` (`sectionsPullbackIso`);
  2. the agreement-point comparison `agreementPointPullbackIso` along `p`;
  3. the comparison of systems `pointCoefficientSectionsIso Ψ (𝟙 X') y'`.

  The Library results `localOperator_eq_agreementPointOperator`,
  `frobeniusTwistedCoefficient_baseChange` and `agreementPointOperator_baseChange` show that the
  first two parts intertwine the local operator at `y` with the local operator at `y'` of the
  pulled back system. `localOperator_comp_pointCoefficientSectionsIso` and
  `correspondenceCoefficient_id` give the third part.
