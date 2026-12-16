# The finite type Néron property and bounded integral points

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §3.8, printed p. 48, first paragraph, describes the finite
type Néron model of the regular centralizer. The source is
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

## Mapping property

Let `R` be a domain with fraction field `F`, and `T` a group scheme over
`Spec F`. An `IntegralModel R F T` is affine, flat and locally of finite type
with an identified generic fibre. Affineness gives quasi-compactness, hence
finite type. `IntegralModel.IsFiniteTypeNeron M` requires `M` to be smooth
and to receive a unique homomorphism from each smooth finite type group
scheme `H` over `Spec R` with a specified identification of its generic
fibre with `T`. The homomorphism respects the two identifications. Smoothness
implies local finite presentation, so the additional finiteness condition on
`H` is `QuasiCompact H.X.hom`. There is no affineness condition on `H`.

This definition uses the comparison among group models in §3.8. It allows
disconnected special fibres. The mapping property of a locally finite type
Néron model uses arbitrary smooth test schemes and differs from this one.

## Boundedness criterion

On the geometric disc take `R = PowerSeries k` and `F = LaurentSeries k`
with `k` algebraically closed. For affine `T`, `HasGreatestBoundedPoints M`
means that the image of integral sections is algebraically bounded and
contains every algebraically bounded subgroup of `T(F)`. The valuation is
`Langlands.LocalField.Laurent.valuativeRel`, the `t`-adic valuation, and
`IsAlgebraicallyBounded` tests the values of each regular function against
a uniform bound for that function.

`FiniteTypeNeronOfBoundedStatement` states that a smooth integral model
satisfying this boundedness condition has the mapping property above, the
integral point map is injective, and any other integral model with the
mapping property admits a unique isomorphism to this model respecting
the generic identifications. This is a derived criterion. It applies even
without a torus hypothesis once greatest boundedness holds. Existence of the
model and verification of its boundedness are separate assertions.

For the criterion, a finite affine cover of `H` allows denominators in the
pullback of a generic regular function to be bounded on all integral
sections. The image of those sections is a subgroup, so greatest boundedness
places it in the target's integral points. Smoothness over the strictly
Henselian disc permits integral functions on affine charts to be detected
by evaluation on sections. One can then extend the generic map chart by
chart. Generic density and separatedness of the target give uniqueness,
gluing and compatibility with the group law. Uniqueness in both directions
gives the isomorphism assertion. The module defines the two predicates and
states the criterion.
