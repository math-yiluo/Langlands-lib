# Local connectedness of the Harris archimedean domain

`Langlands.Shimura.Unitary.HarrisArchimedeanLocalConnected` (namespace
`Langlands.Shimura.CentralSimpleUnitaryData`) proves that the archimedean domain
`C.Domain` of a family of Harris signature charts `C` for central simple unitary
data `D` is locally connected, assuming `A` is finite-dimensional over `ℚ`.

## Main declarations

- `realArchimedeanHomeomorph D C`: the Library real splitting
  `C.realSimilitudesEquiv` (`Langlands.Shimura.Unitary.RealSplitting`), from the
  real similitudes `σ.Points ℝ` of the rational involution of `D` to the
  similitudes of the archimedean matrix involution
  `harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished`, as a
  homeomorphism (real points with the unit topology for the module topology of
  `ℝ ⊗[ℚ] A`).
- `locallyConnectedSpace_harrisDomain D C`: `C.Domain` is locally connected.

## Proof

The rational group scheme of `D` is smooth (Library theorem
`rationalGroupSchemeSmooth`), hence so is its base change to `ℝ`, whose real
points are locally connected by `locallyConnectedSpace_smoothRealPoints`
(`Langlands.AlgebraicGeometry.PointTopology.SmoothRealPointsLocallyConnected`).
The scheme point comparisons `similitudeSchemePointHomeomorph`
(`Langlands.Shimura.Unitary.SimilitudeRingPointTopology`) and the Library base
change homeomorphism `schemePointBaseChangeHomeomorph` identify these real points
with `σ.Points ℝ`. The real matrix splitting `C.realMatrixEquiv` is an
`ℝ`-algebra equivalence between finite-dimensional real vector spaces, so it and
its inverse are continuous, also on units; this makes
`realArchimedeanHomeomorph` a homeomorphism and transports local connectedness
to the archimedean similitudes. `C.Domain` is the quotient of these
similitudes defining the standard archimedean domain (`harrisDomainHom`), and a
quotient of a locally connected space is locally connected.
