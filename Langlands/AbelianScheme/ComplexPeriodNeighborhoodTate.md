# Étale transport of the Tate periods across a period neighborhood

For points `q`, `r` of a period neighborhood `N` of an abelian scheme over a
smooth affine complex base and a path `γ` from `q` to `r` in `N`, this module
compares two ways of moving Tate data from the fibre at `q` to the fibre at
`r`.

- `identityPath` is the isomorphism of fibre functors at the geometric points
  `𝟙 ≫ q` and `𝟙 ≫ r` given by the analytic path (the étale path of
  `ComplexPeriodPath` between the identity-test presentations of the two
  points).
- `levelTransport_periodBasis` and `integralTransport_periodBasis`: étale
  transport along this path carries the division points of each period basis
  vector at `q`, and hence the diagonal period in the full integral Tate
  module, to the corresponding objects at `r`. This uses the continuity of the
  torsion sections in the definition of a period neighborhood.
- `integralTateTransport` and `rationalTateTransport` are the resulting
  transports between the Tate modules of the two fibres (identity-test
  presentations). `rationalTateTransport_eq` writes the rational transport as
  base change of the Tate module of the family, étale transport, and inverse
  base change.
- The rational Tate transport is linear for the finite adeles and compatible
  with the finite-adelic period comparisons and the rational period transport
  of `ComplexPeriodNeighborhoodTransport`
  (`rationalTateTransport_adelicRationalPeriodEquiv`); it carries the
  finite-adelic frame of a regular frame to the finite-adelic frame of the
  transported regular frame.
- `periodFrameUnit_rationalTateTransport`: if two adelic Tate frames at `q` and
  `r` are related by the rational Tate transport, then the frame unit (the
  finite-adelic unit comparing a Tate frame with the adelization of a regular
  frame) of the transported regular frame at `r` equals the frame unit at `q`.

Mathematically this is the compatibility of parallel transport of periods with
étale transport of torsion points: the integral periods of the fibres form a
local system whose reduction modulo `n` is the local system of `n`-torsion
points, and the étale fundamental groupoid acts on torsion points through the
topological one.
