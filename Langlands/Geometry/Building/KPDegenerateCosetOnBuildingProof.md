# The deeper-intersection criterion on the reduced building

`degenerateCosetOfDeeperIntersectionOnBuilding` proves
`DegenerateCosetOfDeeperIntersectionOnBuildingStatement`, the first
assertion of Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), Proposition 13.7.4, printed p. 483, PDF p. 514, for supplied
parahoric and Lie filtration data on the reduced building.

The proof reduces to one apartment. By `HasCommonApartments`, the two
reduced building points are `g • apartmentMap a` and `g • apartmentMap b`
for one rational point `g` and apartment points `a, b`. Adjoint covariance
(`lieFiltrationOnBuilding_smul_apartmentMap`,
`map_adjoint_lieFiltrationPlusOnBuilding` and
`lieFiltrationPlusOnBuilding_apartmentMap` in
`Langlands.Geometry.Building.KPLieFiltrationOnBuilding`) writes each of the
three building lattices as the image under `Ad(g)` of the corresponding
apartment lattice `lieFiltrationReal` or `lieFiltrationPlusReal`. Take
preimages `X₀, Y₀` of the two supplied representatives. Applying
`Ad(g⁻¹)` to the image of `Y₀ - X₀` shows that `Y₀ - X₀` lies in the strict
apartment lattice at `(a, r)`.

The apartment theorem `degenerateCosetOfDeeperIntersection` then gives a
representative `N` of the coset of `X₀` with a contracting cocharacter
`ν`. Its image `Ad(g) N` represents the coset of `X`, because the strict
building lattice is the `Ad(g)`-image of the strict apartment lattice, and
`adjoint_mem_cocharacterPositiveLie_innerIso` shows that the conjugated
cocharacter `ν ≫ innerIso g` contracts it.

The periodicity hypothesis of the statement is not used by this proof.
