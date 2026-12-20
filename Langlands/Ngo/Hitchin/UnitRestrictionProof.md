# Units on a finite locally free cover are represented

`UnitRestriction.unitRestrictionStatement_holds` proves
`Langlands.Ngo.Hitchin.UnitRestrictionStatement`. Let $p : X \to Y$ be finite, flat and
locally of finite presentation. The theorem gives a commutative group scheme $J$ over $Y$
with affine and smooth structure morphism, and group isomorphisms
$$
J(T) \simeq \Gamma(T \times_Y X, \mathcal O)^\times
$$
natural in every $Y$-scheme $T$.

## The proof

**The units presheaf.** `unitsPresheaf p` is the presheaf of commutative groups
$T \mapsto \Gamma(T \times_Y X, \mathcal O)^\times$ on schemes over $Y$: pullback along $p$
followed by `Gm.unitsFunctor X`. If $V$ over $Y$ represents its underlying presheaf of sets,
`CommGrpObj.ofRepresentableBy` gives $V$ the structure of a commutative group object.
`groupOfRepresentableBy` is this group. `ofRepresentableBy` builds a `UnitRestriction` from
`yonedaGrpObjIsoOfRepresentableBy`, in the same way as `Gm` and `Gm.pointsEquiv` in
`Langlands.GroupScheme.Multiplicative`. So it remains to find a representing object whose
structure morphism is affine and smooth.

**The sheaf property.** `isSheaf_units` proves that the units presheaf, with values lifted
to `Type (u + 1)`, is an fppf sheaf. `Gm.representableBy` identifies it with the Weil
restriction `weilRestriction p` of the fppf sheaf of the scheme `Gm.scheme X`.

**Base change.** For a cartesian square with $p$ on the right and $p'$ on the left,
`unitsSquareIso` identifies the units presheaf of $p'$ with the restriction of that of $p$.
It is the identification of test schemes `WeilRestrictionBaseChange.testNatIso` with units of
global functions taken on both sides.

**Finite projective algebras.** Let $B$ be a finite projective $A$-algebra. `affineUnits A B`
is the affine Weil restriction `affineWeilRestriction A B` of `Gm.scheme (Spec B)`, a scheme
over $\operatorname{Spec} A$. The instances `gm_smooth` and `gm_isAffine` give its hypotheses:
`Gm.scheme S` is the base change of $\operatorname{Spec}\mathbb Z[t, t^{-1}] \to
\operatorname{Spec}\mathbb Z$, which is smooth by `LaurentPolynomial.instSmooth`, and it is
affine over an affine base. `affineRepresentableBy` composes `affineWeilRestrictionTestEquiv`,
valid on all test schemes over $\operatorname{Spec} A$, with `Gm.homEquiv`. This shows that
`affineUnits A B` represents the units presheaf of $\operatorname{Spec} B \to
\operatorname{Spec} A$. Naturality comes from `affineWeilRestrictionComparison_natural` and
`Gm.homEquiv_comp`. The structure morphism is smooth by `affineWeilRestriction_smooth`. It is
affine because source and target are affine.

**Affine charts.** Let $b : \operatorname{Spec} R \to Y$. The pullback
$X_R = X \times_Y \operatorname{Spec} R$ is affine (`chart_isAffine`) because $p$ is finite.
Let $B = \Gamma(X_R, \mathcal O)$. The structure map `chartMap` makes $B$ an $R$-algebra, and
`spec_chartMap` identifies $\operatorname{Spec}$ of it with $X_R \to \operatorname{Spec} R$
through `Scheme.isoSpec`. The ring-level forms of finiteness, flatness and finite
presentation then follow: `IsFinite.SpecMap_iff` gives `chart_finite`, and
`HasRingHomProperty.Spec_iff` gives `chart_flat` and `chart_finitePresentation`. Then $B$ is
finitely presented as a module, so it is projective by
`Module.Flat.projective_of_finitePresentation` (`chart_projective`). `chart_isPullback` shows
that $\operatorname{Spec} B \to \operatorname{Spec} R$ is the base change of $p$ along $b$.
With `unitsSquareIso`, `chartRepresentableBy` shows that `chartUnits p b`, which is
`affineUnits R B`, represents the restriction of the units presheaf along $b$. `chartIso`
states this as an isomorphism of lifted presheaves.

**Gluing.** `LocalRepresentation.exists_representation` takes the fppf sheaf, the affine open
cover `Y.affineCover` and the identifications `chartIso`. It produces a scheme $V$ over $Y$
with an isomorphism from its functor of points to the units presheaf.
`LocalRepresentation.property_of_local_representations` shows that the structure morphism of
$V$ is affine and smooth, because both properties are local on the target and hold for every
`chartUnits`. Then `representableByOfIso` turns the isomorphism into a representation of the
units presheaf, and `groupOfRepresentableBy` and `ofRepresentableBy` give the group and its
`UnitRestriction`.

## Source

The statement is an auxiliary formulation for the linear case of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §4.4.1 (p. 59) and §5.1 (p. 90), where the group of units on the
spectral curve describes the symmetries of the Hitchin fibration. The proof builds the
Weil restriction of $\mathbb G_m$ along $p$ over affine charts of $Y$ and glues the pieces
in the fppf topology.
