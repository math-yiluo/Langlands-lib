# The regular quotient over a line bundle

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2.3, (2.2.4),
p. 31, describes the regular gerbe over the characteristic base modulo
scalar dilation. A point of the scalar quotient specifies a line bundle
and a section of the associated characteristic space. Fixing that line
bundle gives the following description on the presenting action groupoid.

`ToralTwist.KostantPair.Centralizer.lineEvaluation` uses the scaling on the
regular centralizer, the adjoint and scalar actions on the Lie scheme, and
the scaling on the characteristic base. All three spaces are twisted by the
same line bundle via `Hitchin.scalarTwist`. The resulting evaluation maps
the twisted group over the parameter to the stabilizer of the field.

`LineGerbeStatement` takes a pinned form with its `KostantPair` and
`Centralizer` data, under `GoodCharacteristic`, and any line bundle over
the base scheme. On the line twist of the regular open the resulting
evaluation satisfies `StabilizerEvaluation.IsGerbePresentation`.

* The action preserves both the characteristic map and the open.
* For every test scheme, each point has an open neighborhood on which the
  given parameter lifts to a regular field.
* Two regular fields with the same parameter are related by an element of
  the group on smooth neighborhoods covering the test scheme.
* The twisted group is affine, smooth and commutative over the twisted
  characteristic base. On every test the evaluation identifies it with the
  full stabilizer of a regular field. Naturality and conjugation equivariance
  are part of `StabilizerEvaluation`, so this identification respects arrows
  between fields.

These are local existence, local connectedness and the band identification
on the presentation. The formulation concerns fields and arrows on tests
before stackification. The local lifts do not require a square root of the
line bundle and are not claimed to glue to a global section.
