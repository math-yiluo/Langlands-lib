# Coordinates of sections in local frames, and their analytification

The namespace `Langlands.Cohomology.ArtinComparison.LocalFrame` collects linear algebra for
local frames of sheaves of modules, that is, isomorphisms `b : free ι ≅ M.over U` from the free
module of finite rank `ι` to the restriction of a sheaf of modules `M` to an open `U`. Most of
it repeats, as public declarations, auxiliary declarations that are private in
`Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraizationReduction`; the
construction `ofSections` is new.

## Frames on a topological space

Let `M` be a sheaf of modules over a sheaf of rings `S` on a topological space `X`.

- `frameBasis b hV`: for `V ≤ U`, the basis of the module of sections `M(V)` over `S(V)` given
  by the frame `b` (Library `freeSectionsBasis`).
- `frameBasis_restrict`: restriction from `V` to `W ≤ V` sends the `j`-th basis element over `V`
  to the `j`-th basis element over `W`.
- `frameBasis_repr_restrict`: the coordinates of the restriction of a section are the
  restrictions of its coordinates. It is an instance of `basis_repr_semilinear`: a map that is
  semilinear over a ring homomorphism `f` and sends one basis to another sends a vector with
  coordinates `x j` to the vector with coordinates `f (x j)`.
- `sectionsHom s`: for a family `s j` of sections of `M` over `U`, the morphism `free ι ⟶ M.over U`
  sending the `j`-th basis section to the restrictions of `s j`
  (`sectionsHom_app_basis`).
- `ofSections s hs : free ι ≅ M.over U`: if for every open `W ≤ U` the map
  `c ↦ ∑ j, c j • s j|_W` from `S(W)^ι` to `M(W)` is bijective, then `sectionsHom s` is an
  isomorphism. Proof: its component over each `W` is the composite of this bijection with the
  coordinate isomorphism of the standard basis of the free module, so it is a linear
  equivalence; these assemble to an isomorphism of presheaves of modules
  (`PresheafOfModules.isoMk`), and the forgetful functor from sheaves is fully faithful.
  `ofSections_hom` identifies its forward morphism with `sectionsHom s`, and
  `frameBasis_ofSections` says that its basis over `V ≤ U` consists of the restrictions of the
  `s j`.

## Frame changes

For a sheaf of commutative rings `S` and two frames `b` on `U` and `c` on `U'`, and an open
`W` contained in both, `frameChange b c h k` is the matrix `(frameBasis b h).toMatrix
(frameBasis c k)` over `S(W)`: its `j`-th column holds the coordinates in the frame `b` of the
`j`-th section of the frame `c`.

- `frameChange_self`: `frameChange b b h h = 1`.
- `frameChange_mul`: `frameChange b c * frameChange c d = frameChange b d`.
- `frameChange_restrict`: restricting the entries from `V` to `W` gives the frame change over
  `W`.
- `map_kronecker`: a ring homomorphism applied entrywise commutes with the Kronecker product.

## Analytification of frames

Let `R` be a scheme over `Spec ℂ` and `M` an `𝒪_R`-module.

- `analyticFrame b`: the frame of the analytification `(complexModuleAnalytification R).obj M`
  on the complex points `complexZariskiOpen R U` of `U`, obtained by pulling back the frame `b`
  along `complexAnalytificationRingMap R` (`pullbackFreeOverIso`).
- `unit_frameBasis`: the unit of `complexModuleAnalytificationAdjunction R` at `M` sends the
  `j`-th section of the frame `b` over `V` to the `j`-th section of `analyticFrame b` over the
  complex points of `V` (`pullbackFreeOverIso_ι_apply`).
- `unit_frameBasis_repr`: hence the coordinates of the image under the unit of a section `x`
  are the analytifications `complexAnalytification R V` of the coordinates of `x`
  (`basis_repr_semilinear`, since the unit is semilinear over `complexAnalytification R V`).
- `frameChange_analytic`: the frame change between `analyticFrame b` and `analyticFrame c` is
  the entrywise analytification of the frame change between `b` and `c`.

The material is elementary linear algebra of local trivializations and follows no particular
source.
