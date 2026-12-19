# Simply connected central covers glued over a pinned affine atlas

Module `Langlands.GroupScheme.Reductive.AffinePinnedAtlasCentralCover`.

## Mathematical content

Let `G` be a reductive group scheme over a scheme `S` and `A` a pinned affine atlas of `G`
(`AffinePinnedAtlas`). Such an atlas has an étale chart `U_i ⟶ S` for each point `i` of
`S`, its disjoint union `U = ∐ U_i` and the surjective étale projection `p : U ⟶ S`.

Suppose each pullback `G_{U_i}` carries a central isogeny `C_i ⟶ G_{U_i}` from a reductive
group scheme with simply connected geometric fibres. Suppose further that these covers are
compatible: for any two chart coordinates `f : T ⟶ U_i`, `g : T ⟶ U_j` with the same image
in `S`, some isomorphism `f^* C_i ≅ g^* C_j` lifts the canonical identification
`f^* G_{U_i} ≅ g^* G_{U_j}`. Then `G` has a simply connected central cover: a central
isogeny `C ⟶ G` from a reductive group scheme with simply connected geometric fibres.

The covers `C_i` glue to a cover `𝒞 ⟶ G_U` on the disjoint union. The compatibility
condition, applied on the pieces of `U ×_S U` lying over pairs of charts, produces an
overlap isomorphism for `𝒞` lifting the canonical one. The descent theorem of
`Langlands.GroupScheme.Reductive.CentralCoverEtaleDescent` then gives the cover of `G`.
This is the gluing step of the construction of simply connected central covers over a
general base (B. Conrad, *Reductive group schemes*, 2014, Exercise 6.5.2(i)).

## Declarations

General lifts of canonical identifications, for any `p : U ⟶ S` and `G` over `S`:

- `Descent.hom_ext_toOriginal`: two maps into `(baseChange r).obj ((baseChange p).obj G)`
  agree if their projections to `G` agree.
- `Descent.pullbackIdentification p a b k ha hb G`: for `a b : T ⟶ U` with
  `a ≫ p = k = b ≫ p`, the canonical isomorphism
  `(baseChange a).obj ((baseChange p).obj G) ≅ (baseChange b).obj ((baseChange p).obj G)`.
  `pullbackIdentification_fst` says that it preserves the projection to `G`.
  `pullIso_pullbackIdentification` says that its pullback along `q : V ⟶ T` is the
  canonical isomorphism for `q ≫ a` and `q ≫ b`.
- `Descent.LiftsIdentification p π a b k ha hb`, for `π : 𝒞 ⟶ (baseChange p).obj G`:
  there is an isomorphism `e : (baseChange a).obj 𝒞 ≅ (baseChange b).obj 𝒞` with
  `e.hom ≫ (baseChange b).map π = (baseChange a).map π ≫ (pullbackIdentification …).hom`.
- `Descent.liftsIdentification_of_components`: if `T` is the disjoint union of schemes
  `Z i` (`IsIso (Sigma.desc q)`) and the lift exists after restriction to each `Z i`, then
  it exists on `T`.

Covers over an atlas:

- `AffinePinnedAtlas.CentralCovers A`: a structure with the following fields.
  - `cover i : GroupScheme (A.chart i).model.base` and
    `toChart i : cover i ⟶ (baseChange (A.chart i).map).obj G`.
  - `isReductive`, `isFibrewiseSimplyConnected` and `isCentralIsogeny`.
  - `exists_lift`: for `f : T ⟶ U_i`, `g : T ⟶ U_j` and `k : T ⟶ S` with
    `f ≫ (A.chart i).map = k = g ≫ (A.chart j).map`, there is an
    `e : (baseChange f).obj (cover i) ≅ (baseChange g).obj (cover j)` such that
    `e.hom ≫ (baseChange g).map (toChart j) ≫ (pullbackComparison … g k hg G).hom =
    (baseChange f).map (toChart i) ≫ (pullbackComparison … f k hf G).hom`.
- `AffinePinnedAtlas.inclusion_isIso`: the chart inclusions decompose `A.space`.
- For `K : A.CentralCovers`:
  - `K.group` is the glued group scheme over `A.space`, with `K.componentIso i` its
    restriction to the chart `i`. Its structure morphism is affine and smooth.
  - `K.groupHom : K.group ⟶ (baseChange A.projection).obj G` is the glued map, with
    restrictions `K.map_groupHom`.
  - `K.group_isReductive`, `K.group_isFibrewiseSimplyConnected` and
    `K.groupHom_isCentralIsogeny hG` give the properties of the glued cover.
  - `K.liftsIdentification_on_charts` and `K.liftsIdentification` give the lifts of
    canonical identifications, first on chart coordinates and then on every test scheme.
  - `K.exists_overlapLift` gives the overlap isomorphism lifting `canonicalOverlap`.
- `CentralCovers.exists_simplyConnectedCentralCover (hG : IsReductive G)`: for every
  `K : A.CentralCovers` there are `C` and `π : C ⟶ G` with `IsReductive C`,
  `IsFibrewiseSimplyConnected C` and `IsCentralIsogeny π`.

## Implemented proof

`hom_ext_toOriginal` cancels `pullbackComparison p r (r ≫ p) rfl G`. It then compares the
two projections of the pullback. The identity `pullIso_pullbackIdentification` is checked
with `hom_ext_toOriginal`, using the projection lemmas `pullbackComparison_hom_fst` and
`pullbackComparison_inv_fst`. `liftsIdentification_of_components` glues the chosen
component lifts with `DisjointComponents.pullbackIsoAlong`. It checks the lifting equation
componentwise with `DisjointComponents.pullHom_ext_along`, using
`pullIso_pullbackIdentification`.

The glued group is `DisjointGroupGluing.group` of the chart covers over the chart
inclusions. Its smoothness is proved in the same way as its affineness in
`Langlands.GroupScheme.Descent.DisjointGroupGluing`. The glued map is
`DisjointComponents.groupHom` of the chart maps followed by `pullbackComparison`.

- Reductivity follows from `IsReductive.of_pointwise_baseChange`, since every point of
  `A.space` lies in a chart.
- Simple connectedness and the central isogeny property follow from the pointwise local
  criteria of `Langlands.GroupScheme.Reductive.CentralCoverLocalCriteria`, applied with the
  chart inclusions.

On chart coordinates `f`, `g`, the lift is the given lift `e` of `exists_lift`, conjugated
by the identifications of the pullbacks of the glued cover with `f^* C_i` and `g^* C_j`.
After the base change of the glued map is expanded (`map_groupHom`, `pullHom_map`), the
lifting equation reduces to `exists_lift` and to an identity between canonical
isomorphisms. That identity is proved with `hom_ext_toOriginal`. For an arbitrary test
scheme `T` and `a b : T ⟶ A.space`, `liftsIdentification` decomposes `T` twice with
`liftsIdentification_of_components`: first along the components met by `a`
(`CoproductComponents.toBase`), then along those met by `b`. Each final piece has chart
coordinates for both maps. `exists_overlapLift` is the case `T = U ×_S U`, where
`pullbackIdentification` for the two projections is `canonicalOverlap`. The final theorem
applies `exists_simplyConnectedCentralCover_of_overlapLift` to `A.projection`, which is
étale and surjective.
