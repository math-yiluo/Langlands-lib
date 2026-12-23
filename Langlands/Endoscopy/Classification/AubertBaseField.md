# The base field for principal Levi descent

The norm datum and the split central translation are defined over a local
field \(F\). The matrices used to describe the twisted GL factor can instead
have coefficients in a quadratic extension \(E\), as in the restriction of
scalars model for unitary groups. The distinction matters both for transfer
factor restriction and for the exceptional polynomial in a central family.

`GLComparison.ofRowsOver F` keeps the charts, tests and ambient rows of the
principal comparison. A Levi row belongs to the selected family when it
restricts from an ambient row via `Row.Restricts F`. Thus both systems of
relative transfer factors in the restriction are over \(F\).

`PrincipalData.ChambersOver F` keeps the Haar conditions, compact levels,
contracting rays and incidence conditions of `PrincipalData.Chambers`.
Its `Deforms` clause uses \(F^\times\), so the polynomial and the relative
transfer factors in `Row.CentralFamily` are over the same field as the norm
datum. This construction does not pull back an exceptional set through the
field norm.

`ofRowsOver_eq` and `PrincipalData.chambersOver_iff` hold by definition
when \(F\) is the GL coefficient field with its specified local topology.
