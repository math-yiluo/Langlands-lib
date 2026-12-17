# Constancy of the marked pair on radicial strata

The module `Langlands.AlgebraicGeometry.StratifiedMonodromyConstancy`
(namespace `Langlands.AlgebraicGeometry.StratifiedMonodromy`) proves two
ingredients of [`StratifiedMonodromyStatement`](StratifiedMonodromy.md).
The first is that the marked inertia and stabilizer are constant over each
stratum. The second is that every stratum contains the image of a rational
point of `N`. This is the step of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §5.4 (published edition,
pp. 95–97), in which a connected family of simultaneous normalizations with
a section has constant monodromy pair.

Throughout, $\gg$ is composition in diagrammatic order. The pair of
`fiberMonodromyPair p ρ b hb s` is the inertia and the stabilizer of the
connected component through the marked point. They are taken for the action
of the group on the fibre `pullback p s` of `p` over a field-valued point `s`
(see [`NormalizationMonodromy`](NormalizationMonodromy.md) and
[`ComponentMonodromy`](ComponentMonodromy.md)).

## Transport and base change of the pair

- `componentPair_iso`: let $e\colon C_0\cong C_1$ be an isomorphism of schemes
  with group actions, with $a_{0,g}\gg e = e\gg a_{1,g}$ for all $g$. Then the
  inertia and the stabilizer of the component of $e(x_0)$ equal those of the
  component of $x_0$. The equivariant inclusions of
  `componentMonodromyStatement` are applied to $e$ and to $e^{-1}$. The point
  $e^{-1}(e(x_0))=x_0$ closes the circle.
- `pullbackAction` and `pullbackSection`: for `t : T ⟶ S`, the action on
  `Over.mk p` induces an action on `Over.mk (pullback.snd p t)` through the
  pullback functor `Over.pullback t`. The section `b` induces the section
  `pullback.lift (t ≫ b) (𝟙 T) _` (`pullbackSection_snd`).
- `fiberMonodromyPair_pullback`: for a field-valued point `s` of `T`, the pair
  of the pulled-back family at `s` equals the pair of the original family at
  `s ≫ t`. The proof applies `componentPair_iso` to the pasting isomorphism
  `pullbackLeftPullbackSndIso p t s` from `pullback (pullback.snd p t) s` to
  `pullback p (s ≫ t)`. Equivariance and the image of the marked point are
  checked by comparing projections into the pullbacks.
- `transportAction` and `fiberMonodromyPair_transport`: an action on
  `Over.mk p` is transported along an equality `p = p'` of morphisms. The
  underlying automorphisms (`transportAction_left`) and the pair do not change.
  This is needed because the composite of the base-changed normalization with
  its structure map is equal, but not syntactically equal, to the second
  projection of the pullback.

## Inverse images of strata

Let `R : RadicialStratification p` for `p : N ⟶ A`, and let $N_i$ be
`pullback p (R.inclusion i)`, the inverse image of the stratum $i$.

- `irreducibleSpace_pullback_inclusion`: the projection $N_i\to$ `R.piece i`
  is finite, hence closed, as well as universally injective and surjective.
  It is therefore a homeomorphism
  (`isHomeomorph_iff_continuous_isClosedMap_bijective`). The piece is
  integral, so $N_i$ is irreducible. `connectedSpace_pullback_inclusion`
  records that $N_i$ is connected.
- `exists_lift_pullback_inclusion`: let `s` be a point of `N` with values in a
  field whose image lies in stratum $i$. Then `s` factors through
  $N_i\to N$. Since `R.inclusion i` is an immersion, a morphism from the
  reduced scheme `Spec K` with image in its range factors through it
  (`Langlands.AlgebraicGeometry.AlgebraicSpace.OrbitStratumActionRestriction.exists_lift_of_isImmersion`). The
  factorization is completed by the universal property of the pullback.

## Rational representatives

`representative`: let $k$ be algebraically closed, with `a : A ⟶ Spec k` and
`p` locally of finite type. Every stratum index $i$ then has a $k$-point `s`
of `N` with `s ≫ p ≫ a = 𝟙` lying over stratum $i$. The set
$p^{-1}(\{z \mid \mathrm{label}(z)=i\})$ is locally closed, since the strata
are locally closed. It is nonempty: the piece is integral, hence nonempty,
and the projection $N_i\to$ `R.piece i` is surjective. The scheme `N` is
locally of finite type over a field and hence Jacobson
(`LocallyOfFiniteType.jacobsonSpace`), so this set contains a closed point
$n$ of `N` (`nonempty_inter_closedPoints`). Mathlib's `pointOfClosedPoint`
gives the $k$-point through $n$, which is a section of `p ≫ a`.

## Constancy on strata

`constant_pair` takes the following inputs:

- the statement `NormalizationMonodromyStatement`;
- a marked cover family `D`;
- a radicial stratification `R` of `p`;
- an equivariant simultaneous normalization `M` over `p`;
- a lift `b` of the mark (`D.IsLift M b`);
- a hypothesis `hred`: every base change of `q ≫ pullback.fst a x` along a
  pullback square is a reduced curve family (`IsReducedCurveFamily`).

It produces a function `F` from strata to pairs. For every geometric point
`s` of `N`, the pair of `M` at `s` is `F` of the stratum of the image of `s`
in `A`.

For a stratum $i$, let $\iota\colon N_i\to N$ be the projection and let $y$
be `pullback.snd (q ≫ pullback.fst a x) p`. The proof applies
`NormalizationMonodromyStatement` over the connected scheme $N_i$ to the
following data:

- the family `pullback.snd y ι`, which is a reduced curve family by `hred`
  applied to the pasted pullback square;
- the base-changed normalization `normalizationBaseChange y M.family.ξ ι`.
  It is a simultaneous normalization by part two of
  `simultaneousNormalizationFibers`, applied to $y$, which is itself a reduced
  curve family by `hred`;
- the transported base-changed action and the base-changed section.

Tameness passes to the base change. A geometric fixed point of $g$ on the
pulled-back normalization maps by `pullback.fst` to one on `M.family.Z`. By
equivariance of `M.family.toFamily` it then maps to one on `Y`
(`hasGeometricFixedPointIn_of_pullback`). The tameness field of `D` gives an
order $n$ invertible in $k$, which is therefore invertible in the global
sections of $N_i$ (`isUnit_natCast_of_field`). The normalization statement
gives one pair $(I,W)$ for all geometric points of $N_i$. A geometric point
of `N` over stratum $i$ factors through $N_i$ by
`exists_lift_pullback_inclusion`. `fiberMonodromyPair_pullback` and
`fiberMonodromyPair_transport` identify its pair with $(I,W)$. Choosing such
a pair for each stratum defines `F`.
