# Identity and composition laws for pullback maps with constant coefficients

All declarations are in the namespace
`Langlands.Cohomology.SemilinearQuasiEtaleConstantPullback`.

This module proves that the pullback maps
`constantSmoothCohomologyPullback` of `SemilinearQuasiEtaleConstantPullback`
are functorial. The map along a composite is the composite of the maps, and the
map along an identity is the identity. With these laws, the maps
\(H^q(Y\{G\}, N)\to H^q(X\{G\}, N)\) on the model's smooth cohomology with
constant coefficients, along the arrows of a diagram of spaces, form a diagram
of functors of the coefficient module \(N\). As in
`SemilinearQuasiEtaleConstantPullback`, \(H^q(X\{G\}, N)\) denotes
`smoothCohomology` of the constant smooth sheaf on the Library's twisted
compact-probe model.

## Setting

The setting is that of `SemilinearQuasiEtaleSmoothPullbackComp`. There are
arrows `f : X ⟶ Y` and `g : Y ⟶ Z` of `SpaceOverField.{u, v}` with
`QuasiEtaleTransfer`, a group `G` acting through `ρX`, `ρY`, `ρZ`, and
equivariance hypotheses `hρf`, `hρg`, `hρfg` (and `hρid` for `𝟙 X`). `R` is a
commutative ring in `Type (max (u + 1) (v + 1) z w)` and `M` is `ModuleCat R`.
For the statements on smooth sheaves and cohomology, `G` is a topological group
and the three lift systems have `HasFiniteEquivariantRefinements` for the
twisted topologies. The constant smooth sheaf functor of an action `P` is
`discreteConstantSheaf (semilinearCompactLiftSystem P)` on the twisted topology,
as in `SemilinearQuasiEtaleConstantPullback`.

## Module sheaves

`constantSheafPullbackIso_inv_comp R hf hg ρX ρY ρZ hρf hρg hρfg N` concerns
maps from the constant sheaf of `N` over `X` to the pullback along `f` of the
pullback along `g` of the constant sheaf of `N` over `Z`. It states that the
inverse of `constantSheafPullbackIso` along `f ≫ g` followed by
`sheafPullbackCompIso` equals the inverse along `f` followed by the pullback
along `f` of the inverse along `g`. Both sides are maps out of a sheafification,
so they agree once they agree after the unit of sheafification
(`sheafify_hom_ext`). By `toSheafify_constantSheafPullbackIso_inv_app_hom` both
composites become units of sheafification over `Z` at the constant presheaf. At
a test object `U` they are evaluated at the two images of `U` over `Z`. These
are related by the reassociation arrow `twistedQuasiEtalePostcomposeCompInv U`,
which the constant presheaf sends to the identity. Naturality of the unit
identifies them.

`constantSheafPullbackIso_inv_id R ρX hρid N` states in the same way that the
inverse of `constantSheafPullbackIso` along `𝟙 X`, followed by
`sheafPullbackIdIso`, is the identity.

## Smooth sheaves

`discreteConstantSheafPullbackIso_hom_comp` gives the same compatibility for
`discreteConstantSheafPullbackIso` and `gSheafPullbackCompIso`, stated for the
forward maps. The inverse of `gSheafPullbackCompIso` at the constant smooth
sheaf of `N` over `Z`, followed by the identification along `f ≫ g`, equals the
pullback along `f` of the identification along `g` followed by the
identification along `f`. The proof maps the inverse statement through the
fully faithful inclusion of smooth sheaves into sheaves. There it is
`constantSheafPullbackIso_inv_comp`, because `discreteConstantSheafPullbackIso`
is obtained from `constantSheafPullbackIso` by `Functor.fullyFaithfulCancelRight`.
The proof then inverts the resulting equality of isomorphisms.
`discreteConstantSheafPullbackIso_hom_id` states that along `𝟙 X` the
identification is the component of `gSheafPullbackIdIso`.

## The laws on smooth cohomology

`constantSmoothCohomologyPullback_comp R hf hg ρX ρY ρZ hρf hρg hρfg q`:

`constantSmoothCohomologyPullback` along `f ≫ g` in degree `q` equals
`constantSmoothCohomologyPullback` along `g` followed by
`constantSmoothCohomologyPullback` along `f`, as natural transformations from
the constant-coefficient smooth cohomology of `Z` to that of `X`.

`constantSmoothCohomologyPullback_id R ρX hρid q`:

`constantSmoothCohomologyPullback` along `𝟙 X` is the identity transformation.

For the composition law at a module `N`, write `A` for the constant smooth sheaf
of `N` over `Z`. The left side is `smoothCohomologyPullback` along `f ≫ g` at
`A`, followed by smooth cohomology of the identification along `f ≫ g`. By
`smoothCohomologyPullback_comp` it equals the map along `g` at `A`, then the
map along `f` at the pullback of `A`, then smooth cohomology of the inverse of
`gSheafPullbackCompIso` and of the identification along `f ≫ g`. The right side
contains smooth cohomology of the identification along `g`, followed by the map
along `f`. Naturality of `smoothCohomologyPullback` along `f` moves this past
the map along `f`. Then `discreteConstantSheafPullbackIso_hom_comp` identifies
the two sides. The identity law follows from `smoothCohomologyPullback_id` and
`discreteConstantSheafPullbackIso_hom_id`.

## Sources

M. Harris, *Galois properties of cohomological automorphic forms on GL(n)*,
J. Math. Kyoto Univ. 39-2 (1999), 299–318, printed p. 309 from (4.3) to
Proposition 4.4, and p. 310. Literature ID
`harris-1999-cohomological-automorphic-forms-525a222c4489ee9d`. Here \(\ell\)
is a rational prime and \(\mathcal{O}\) is the ring of integers of
\(L_\ell = L \otimes_{\mathbf{Q}} \mathbf{Q}_\ell\), where \(L\) is the
number field of definition of the coefficient representation (§3, printed
pp. 306–307), and \(\mathcal{O}_m = \mathcal{O}/\ell^m\mathcal{O}\). Harris
takes the constant étale sheaf of a free \(\mathcal{O}_m\)-module on the
Shimura variety \(S(GG, X_{n-1})_{K(N,m)}\) of level \(K(N,m)\), and states
that the spectral sequences are \(GG(\mathbf{A}_f^p)\)-equivariant as
\(K(N,m)^p\) varies. Such equivariance presupposes functorial maps along the
level maps. This module proves functoriality only for the model's pullback
maps with constant coefficients for an arbitrary commutative ring and module.
Identifying these maps with Harris's level maps requires a comparison between
the model's smooth cohomology and the geometric étale cohomology in
Proposition 4.4 that is compatible with pullback.

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished manuscript, 1996), §1.2, pp. 3–5, for inverse images along
morphisms of spaces with operators and \(H^q(X\{G\}, F)\). Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`.
