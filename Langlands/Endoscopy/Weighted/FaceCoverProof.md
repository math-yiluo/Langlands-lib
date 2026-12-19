# The preimage of a face Levi subgroup in the simply connected cover

This module proves `Langlands.Endoscopy.Weighted.FaceCoverStatement`, stated
in `Langlands.Endoscopy.Weighted.CentralizerCover`, as the theorem

`Langlands.Endoscopy.Weighted.faceCover : FaceCoverStatement.{u, v, w, w'}`.

Source: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §1.3, p. 107 (for a subgroup \(H\) of \(G\),
\(H_{sc}\) is the preimage of \(H\) in \(G_{SC}\)) and §4.4, p. 144 (for
\(L\in\mathcal L^G(R)\), \(L_{sc}\) is the preimage of \(L\) in \(G_{SC}\)). In
§4.4 the ambient group is the connected centralizer \(D\) of the descent.

## The statement

For a face Levi subgroup `FLv : FaceLevi A.Rr A.V Q` of the connected
centralizer \(D\) = `P.D` (the centralizer \(L_Q\) in \(D\) of the cocharacter
`FLv.ν ≫ A.V.f` of \(A_R\), represented by `FLv.incl : FLv.group ⟶ P.D`) and
`Cv : CentralizerCover L` (the simply connected cover
\(D_{SC}\) = `Cv.cover` of the derived group of \(D\), with
`Cv.πD ≫ Cv.d : D_SC ⟶ D` and the preimage \(R_{sc}\) = `Cv.leviSc` of \(R\)),
the statement asks for a `FaceCover Cv FLv`: an affine group scheme
\(L_{sc}\) with `incl : L_sc ⟶ D_SC` representing the preimage under
`Cv.πD ≫ Cv.d` of the centralizer subgroup functor of the cocharacter, a map
`π : L_sc ⟶ L_Q` with `π ≫ FLv.incl = incl ≫ Cv.πD ≫ Cv.d`, and
`rS : R_sc ⟶ L_sc` with `rS ≫ incl = Cv.iR`.

## The construction

\(L_{sc}\) is the fiber product
\(L_Q\times_D D_{SC}\) = `pullback FLv.incl (Cv.πD ≫ Cv.d)` in the category
`GroupScheme (Spec F) = Grp (Over (Spec F))`, which has pullbacks because the
forgetful functor `Grp.forget` creates limits (Mathlib,
`Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits`).

- `incl` is the second projection `pullback.snd` and `π` the first projection
  `pullback.fst`; the square `map` is `pullback.condition`.
- `rS` is `pullback.lift (Cv.πR ≫ FLv.rL) Cv.iR`: the two maps agree in \(D\)
  because `FLv.inLevi` (`rL ≫ incl = L.l ≫ L.p`) and `Cv.leviMap`
  (`πR ≫ L.l ≫ L.p = iR ≫ πD ≫ d`) give
  `(Cv.πR ≫ FLv.rL) ≫ FLv.incl = Cv.iR ≫ Cv.πD ≫ Cv.d`; `inLevi` is
  `pullback.lift_snd`.

## Lemmas proved here

- `Langlands.GroupScheme.isPullback_pullback_hom`: for group-scheme
  homomorphisms `i : K ⟶ G` and `f : H ⟶ G` over any base, the projections of
  the fiber product `pullback i f` of group schemes form a pullback square of
  the underlying morphisms of schemes over the base. Proof: `Grp.forget`
  preserves the pullback (`IsPullback.map`).
- `Langlands.GroupScheme.SubgroupFunctor.IsRepresentedBy.comap_pullback_snd`:
  if `i : K ⟶ G` represents a subgroup functor `F` of `G`, then for every
  homomorphism `f : H ⟶ G` the projection `pullback.snd i f` represents the
  preimage `F.comap f`. Proof: `pullback.snd` is a monomorphism as the base
  change of the monomorphism `i` (`IsPullback.mono_snd_of_mono`). A point
  `x` of `H` lies in `F.comap f` exactly when `x ≫ f` factors through `i`
  (`IsRepresentedBy` gives `range i = F`), and such a factorization `z` gives
  the point `hp.lift z x` of the fiber product with second projection `x`;
  conversely a point `y` of the fiber product gives the factorization
  `y ≫ pullback.fst` of `(y ≫ pullback.snd) ≫ f`.

## Proof of `faceCover`

- `represents` is `IsRepresentedBy.comap_pullback_snd` applied to
  `FLv.represents` and `Cv.πD ≫ Cv.d`.
- `affine`: applying the forgetful functor to schemes to
  `isPullback_pullback_hom` gives a pullback square of schemes. The schemes
  `FLv.group.X.left` and `P.D.X.left` are affine (they are affine over
  `Spec F`), so `FLv.incl` is an affine morphism (`isAffineHom_of_isAffine`),
  and its base change `pullback.snd` is affine
  (`MorphismProperty.of_isPullback`, as affine morphisms are stable under base
  change). The structure morphism of the fiber product is `pullback.snd`
  followed by the structure morphism of `Cv.cover`, which is affine
  (`Cv.affine`), so it is affine.
- `π`, `map`, `rS` and `inLevi` are as in the construction above.
