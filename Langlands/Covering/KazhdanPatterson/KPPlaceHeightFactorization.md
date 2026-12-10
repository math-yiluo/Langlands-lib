# Factorization of the Iwasawa height by places

The flat twist in Kazhdan and Patterson, *Metaplectic forms*, §I.2, p. 62, is the
diagonal character of an Iwasawa decomposition. The tensor expression for the
long integral in Proposition II.1.2, p. 110, uses the corresponding twists of the
local sections. Here `kpLocalEmbeddedIwasawaHeight` defines the local height as
the adelic Borel Iwasawa height of an element included at a single place.

Restriction along an idempotent adele with integral finite part preserves the
standard compact subgroup. At each archimedean place its component is either
zero or one, so the restricted matrix there is the identity or the original
orthogonal or unitary matrix. At finite places the restriction has integral
entries and inverse entries. Both restrictions along complementary idempotents
preserve the Borel subgroup as well. Given a Borel times compact factorization,
the norm of each diagonal entry is multiplicative across the two restrictions,
and hence so is the complex Iwasawa height.

For a restricted family of local cover elements, the projection of a family
in the lifted levels belongs to the standard compact subgroup. Single-place
heights are therefore one on the lifted levels and are invariant under right
translation by those levels. Splitting off the singletons in a finite set
containing all components outside their lifted levels gives
`borelIwasawaHeightCharacter_coverMap_eq_finprod`. The complementary family has
height one. For a pure tensor with factors one on the lifted levels away from a
finite set, the finite product of the local heights multiplies the finite
product of the local factors to give `flatBorelFamily_coverMap_eq_finprod`.
