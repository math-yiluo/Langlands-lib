# Pullback of the Kummer class on the derived unit

`Langlands.Geometry.derivedChern` proves `DerivedChernStatement`. Additivity
is `DerivedChern.additive`; the pullback equation is `DerivedChern.naturality`.
The pullback equation identifies the left derived pullback of the class with the
transport of the rational Kummer class between complexes concentrated in
degree zero, allowing a shift on the target.

## Additivity

By definition, `DerivedChern.chern` precomposes `RationalChern.chern` with
two fixed arrows: the inverse of `tateTwistDerivedZeroIso` and the degree-zero
image of `ChernSource.generator`. `RationalChern.additive` gives additivity of
the rational class, and composition in the preadditive derived category is
bilinear (`Preadditive.comp_add`).

## Comparison on the unit

The two private lemmas `on_unit` and `transport` hold for an additive functor
$F:\mathcal C\to\mathcal D$ preserving finite limits and finite colimits, where
$\mathcal C$ and $\mathcal D$ are Grothendieck abelian, closed braided monoidal
and monoidal preadditive, have derived categories and have functorial flat
resolutions. Let $S$ denote passage to the derived category in degree zero.

Given a map $m:F(\mathbf 1)\to\mathbf 1$, the lemma `on_unit` compares two
arrows from $LF$ of the derived unit to $S(\mathbf 1)$. The first identifies
the derived unit with $S(\mathbf 1)$ and uses the comparison
$LF\simeq D(F)$, the isomorphism $D(F)S\simeq SF$ and $S(m)$. The second
applies the counit of the left derived functor at the homotopy category unit,
localizes the map on single complexes induced by $m$ and identifies the
derived unit of $\mathcal D$ with $S(\mathbf 1)$.

The inverse of the unit comparison $S(\mathbf 1)\simeq\mathbf 1$ reduces
to the identity by computing the unit maps of the two localizations, as in
`WeilConjectures.CategoryTheory.Normalized.NormalizedScalarUnitAdjunction`.
Apply the counit factorization of
`WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.CounitFac`
to the single complex on the unit. Cancel the inverse of the exact functor's
factorization isomorphism. The remaining equality is compatibility of the
single-complex isomorphism with localization, followed by functoriality on $m$.

## Transport of a class

Let $x:S(A)\to S(B)[n]$, let $a:\mathbf 1\to A$, and assume that $LF$ commutes
with shifts compatibly with $LF\simeq D(F)$. The lemma `transport`
uses this shift compatibility and the naturality of $LF\simeq D(F)$ at $x$.
The given pullback square for $x$ then replaces the transported class by the
class downstairs on the new source. Naturality at $S(a)$ and the comparison
of single complexes move the generator across the source map. The assumed
square for $a$ gives the new generator preceded by $m$. The unit calculation
`on_unit` identifies this composite with the required one from $LF(\mathbf 1)$.

## The pullback equation

`DerivedChern.naturality` applies `transport` in degree two to the exact
inverse image of modules `RationalChern.pull ℓ g`. The shift compatibility is
`CondensedRing.commShift_leftDerivedUpperStarIsoMapDerivedCategory_hom`. The
class square is `RationalChern.naturality` and the generator square is
`ChernSource.naturality`. Here $m$ is `ChernSource.pullUnit ℓ g`, the inverse
of the unit map of the strong monoidal pullback. The two endpoint composites
are by definition the derived unit isomorphism
`CondensedRing.leftDerivedUpperStarUnitIso` and the shifted Tate isomorphism
`upperStarShiftTateTwistDerivedIso`.
