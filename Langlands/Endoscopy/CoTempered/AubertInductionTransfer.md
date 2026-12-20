# Aubert duality of induced representations: maps, subcategories and charts

`Langlands.Endoscopy.CoTempered.AubertInductionTransfer` holds the category-theoretic
consequences of an opposite-induction isomorphism of the kind in AGIKMS Theorem
B.2.3(5) (Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix B, p. 159):
for a parabolic `P = MN` with opposite `P̄`, the Aubert dual `D_G` of a normalized
induction `i_P σ` is the normalized induction `i_{P̄}(D_M σ)` of the Aubert dual of
`σ`, naturally in finite-length `σ`. Everything here is stated for arbitrary
functors; nothing in this file identifies the functors with Aubert duality or
parabolic induction, and nothing here proves such an isomorphism. The file supplies
the three manipulations that Appendix B.3 needs once one is given: the image of
induced maps, the passage to full subcategories, and the transport to another group
along an isomorphism of groups.

## Induced maps

For functors `D : C ⥤ C`, `DL : C' ⥤ C'` and `I I' : C' ⥤ C` and a natural
isomorphism `N : I ⋙ D ≅ DL ⋙ I'`:

- `dualMap_inductionIso N f : dualMap D (N.app X) (N.app Y) (I.map f) = I'.map (DL.map f)`.
  Here `dualMap D ι ι' f = ι.inv ≫ D.map f ≫ ι'.hom` is the map of
  `Langlands.Endoscopy.CoTempered.AubertOperatorStatement`. The proof is the
  naturality square of `N` at `f`.
- `dualMap_inductionIso_of_eq` is the same equation when the target identification is
  given as a composite `ιZ ≪≫ μ` equal to `N.app Y`. This is the shape of the field
  `dualE` of `AubertPiece` (in `AubertComparisonStatement`): when the tempered
  extension is `E = I.map e`, `ιY = N.app τw` and `ιZ ≪≫ μ = N.app τ`, the field
  `dualE` holds with the Levi map `DL.map e`. This is the compatibility with maps of
  inducing representations used in AGIKMS §B.3.

## Full subcategories

`liftInductionIso Q QL hD hDL hI hI' N` turns a natural isomorphism
`QL.ι ⋙ I ⋙ D ≅ QL.ι ⋙ DL ⋙ I'`, defined only on the objects satisfying `QL`, into a
natural isomorphism of the functors induced between the full subcategories `QL` and
`Q`, given that `D`, `DL`, `I`, `I'` preserve the properties (`hD`, `hDL`, `hI`,
`hI'`). The induced functors are the `ObjectProperty.lift`s of `Q.ι ⋙ D`,
`QL.ι ⋙ DL`, `QL.ι ⋙ I` and `QL.ι ⋙ I'`; this is how functors on all smooth
representations act on the full subcategories of finite-length representations,
which are the categories `Q`, `QL` of `AubertModel`. The components are the
components of `N`, so `dualMap_inductionIso` applies on the subcategories.

## Transport along equivalences

Let `ε : C ≌ E` and `ε' : C' ≌ E'` be equivalences (for smooth representations, the
pullback equivalences `SmoothRep.pullbackEquivalence` along isomorphisms of
topological groups) and `J J' : E' ⥤ E` functors with
`α : I ⋙ ε.functor ≅ ε'.functor ⋙ J` and `α' : I' ⋙ ε.functor ≅ ε'.functor ⋙ J'`
(for normalized inductions, the isomorphisms `GroupTransport.inductionIso`).

- `inverseInductionIso ε ε' α : J ⋙ ε.inverse ≅ ε'.inverse ⋙ I`, composed from `α`,
  the counit of `ε'` and the unit of `ε`.
- `transportProperty ε' QL` is the property `X ↦ QL (ε'.inverse.obj X)` on `E'`, and
  `transportBack ε' QL` the functor from its full subcategory to that of `QL` given
  by `ε'.inverse`.
- `transportInductionIso ε ε' QL α α' N` : from
  `N : QL.ι ⋙ I ⋙ D ≅ QL.ι ⋙ DL ⋙ I'` it gives
  `(transportProperty ε' QL).ι ⋙ J ⋙ (ε.inverse ⋙ D ⋙ ε.functor) ≅
  (transportProperty ε' QL).ι ⋙ (ε'.inverse ⋙ DL ⋙ ε'.functor) ⋙ J'`,
  the same relation for the conjugated functors. It is the composite of
  `inverseInductionIso` whiskered by `D ⋙ ε.functor`, of `N` whiskered by
  `transportBack` and `ε.functor`, and of `α'`.

Applied with the pullback equivalences of a chart isomorphism between an abstract
group of rational points and a concrete group, it moves an opposite-induction
isomorphism for the rational group to the concrete group, its conjugated duality
functors, and its concrete normalized inductions; `liftInductionIso` then gives the
isomorphism on the finite-length subcategories used by `AubertModel`.

## Provenance

Derived. The statements are formal consequences of naturality and of the unit and
counit of an equivalence. They record the bookkeeping by which AGIKMS §B.3 (the
setup before Proposition B.3.2 and its proof, pp. 159–161) applies Theorem B.2.3(5)
together with the functoriality of Aubert duality to operators and maps between
induced representations, and by which the abstract groups of rational points are
matched with the concrete groups of `AubertModel`.
