# Betti sections of the finite classical coefficient covers

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.2, pp. 94–95, build the finite coefficient sheaves of a Shimura variety
from the Galois covers between its levels and the reductions of a stable
lattice. The module `Langlands.Shimura.PEL.HarrisTaylorCMClassicalAssociatedSystem`
describes the complex analytic version of these sheaves on the complex level
`X = (cmHarrisComplexOverTower …).obj U` as sheaves associated to the
topological coefficient covers `Y(i)` with the coefficient modules
`M(i) = (cmHarrisCoefficientDiagram D ρ p U ℓ _).action i`. The module
`Langlands.Shimura.PEL.HarrisTaylorCMBettiLatticeDescent` defines the finite
Betti sections `cmHarrisBettiCoefficientSections D C ρ p U ℓ _ O j` on an open
`O` of the Betti level `Sh = cmHarrisComplexPoints D C U`: the locally
constant functions on the preimage of `O` at the fine coefficient level that
are equivariant for the deck action of `U`. This module identifies the
sections of the associated sheaves over an open of the complex points with
products of these finite Betti sections.

Throughout, `u : CMHarrisComplexUniformization …` is a complex
uniformization, `Xcl = ArtinComparison.complexPoints X`, and
`CMHarrisComplexUniformization.baseChangedHomeomorph … u U` identifies `Xcl`
with `u.index × Sh`, the index set carrying the discrete topology. An open
`O` of `Xcl` gives the test object `W(O) = (opensInclusion Xcl).obj O` of the
local-homeomorphism site.

## Splitting the product with an open

- `cmHarrisCoefficientComponentOpen … O j` is the open of `Sh` induced by `O`
  on the copy labelled `j`, namely
  `productComponentOpen (baseChangedHomeomorph … u U) O j`.
- `cmHarrisCoefficientOpenProductHomeomorph … O i` is a homeomorphism from
  the domain of the product `(Y(i)).V ⨯ W(O)` to the disjoint union over
  `j : u.index` of the preimages of `cmHarrisCoefficientComponentOpen … O j`
  at the fine level `i`. It composes `productOpenPreimageHomeomorph` with
  `productComponentPreimageHomeomorph`, applied to the description
  `cmHarrisComplexCoefficientCoverHomeomorph` of the cover as a disjoint
  union of fine Betti levels.
- `cmHarrisCoefficientOpenProductHomeomorph_fst`: the label and the fine
  point of the image of `x` are the value of
  `cmHarrisComplexCoefficientCoverHomeomorph` at the first projection of `x`.

A private lemma shows that, under this homeomorphism, the deck map
`productDeckPoint` of the class of `a` in `U` keeps the label and acts on the
fine point by `cmHarrisBettiCoefficientDeck`. It follows from
`cmHarrisComplexCoefficientCoverHomeomorph_deck` and the first projection
of `prod.map`.

## Sections

`cmHarrisCoefficientOpenProductSectionsEquiv … O i` is an `R`-linear
equivalence, `R = HarrisCoefficientIntegers K p`, from
`topologicalAssociatedSections R (Y(i)) (M(i)) W(O)` (equivariant locally
constant functions on the domain of `(Y(i)).V ⨯ W(O)`) to the product over
`j : u.index` of the finite Betti sections on
`cmHarrisCoefficientComponentOpen … O j` at level `i`. A function is composed
with the inverse homeomorphism on each component; the deck lemma turns the
equivariance condition into the equivariance condition of the Betti sections.
Injectivity holds because the inverse homeomorphism is surjective. A family
of Betti sections is glued with `locallyConstantSigmaEquiv` and pulled back
along the homeomorphism.

`cmHarrisClassicalAssociatedSectionsIso … O i` is the resulting isomorphism
in `ModuleCat R` from the sections over `W(O)` of the associated sheaf
`(constantAssociatedFunctor (topology Xcl) (Y(i))).obj (M(i))` to that
product. It composes `constantTopologicalAssociatedSectionsIso` with the
linear equivalence.
`cmHarrisClassicalAssociatedSectionsIso_hom_apply` computes the value of the
`j`-th component at `x` as `constantAssociatedSectionFunction` of the
section at the inverse image of `⟨j, x⟩`.

## Transitions and restriction

- `cmHarrisCoefficientOpenProductHomeomorph_map`: let `f : i ⟶ j` in `ℕᵒᵖ`,
  `a : u.index` and `x` a point of `C.Domain × G(𝔸_f)` whose image under
  `cmHarrisComplexProjection D C U` lies in the open of the copy `a`. Write
  `Q_i x` for its image `cmHarrisBettiCoefficientProjection` at the fine
  level `i`. The cover transition `prod.map (classical image of the
  transition of the covers) (𝟙 W(O))` sends the inverse image of `⟨a, Q_i x⟩`
  to the inverse image of `⟨a, Q_j x⟩`. The proof combines
  `cmHarrisComplexCoefficientCoverHomeomorph_map` with
  `cmHarrisComplexPointTower_inclusion_projection`.
- `cmHarrisCoefficientComponentOpen_mono`: `O' ≤ O` implies the same inclusion
  of the induced opens on every copy.
- `cmHarrisCoefficientOpenProductHomeomorph_restrict`: for `O' ≤ O`, the map
  induced on the products by the inclusion of opens keeps the label and the
  fine point.
- `cmHarrisClassicalAssociatedSectionsIso_hom_restrict`: the isomorphism
  intertwines restriction of associated sections from `W(O)` to `W(O')` with
  restriction of functions along the inclusion of the fine preimages. It
  follows from `constantAssociatedSectionFunction_restrict` and the previous
  statement.

The topology of the Betti level, of its covers and of the complex points is
the one fixed by the Library; the module adds only the discrete topology on
the index set and the scheme point topology on the complex points of each
level as local instances.
