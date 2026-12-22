# Matrix coordinates of a chart from a Chevalley model

The module `Langlands.Endoscopy.Weighted.FacetOrbitDepthModel` builds the matrix
coordinates `Chart.MatrixRealization` (module
`Langlands.Endoscopy.Weighted.FacetOrbitDepthMatrix`) of a chart `M : Chart W P` from a
Chevalley model of the split pinning of the chart, with one hypothesis left open: that
the matrices of the root vectors have entries of nonnegative valuation. Throughout, `K`
is the separable closure of `F`, `ord` is `LocalField.algebraicExtensionAddValuation F K`,
`extG M.G` is the base change of `M.G` to `K`, and `S = M.p.toSplitPinning` is the split
pinning of `extG M.G` carried by the chart.

## The data

A Chevalley model consists of Chevalley data `E` on the based root datum
`(S.rootDatum, S.base)` and a Chevalley group `H : E.ChevGroup K`: a group `H.H` over
`K` with a closed embedding `H.i` into `GL_n` (`n = E.n`) and a homomorphism `H.t` from
the split torus with character lattice `characterLattice S.torus`, whose composite with
`H.i` is the diagonal torus `E.torusToGL K` acting on the `c`-th basis vector through
the weight `E.wt c` (`ChevGroup.t_comp`). Compare it with the chart
through

- a group isomorphism `ψ : H.H ≅ extG M.G`;
- a torus isomorphism `τ` from the split torus of `characterLattice S.torus` to
  `S.torus`;
- the square `hsq : H.t ≫ ψ.hom = groupHom τ.hom ≫ S.inclusion`;
- `hτ`: transport along `τ` carries the model character `charOf K χ` back to `χ`.

The pinned comparison `S.chevalleyIso H` (module
`Langlands.GroupScheme.SplitExistence.PinnedChevalleyModel`) supplies all of these: its
`groupIso` and `torusIso`, its field `square`, and `hτ` is the theorem
`chevalleyIso_charOf`, proved from `SplitPinning.chevalleyIso_lattices`.

## Definitions

Write `κ = Lie.kernelBaseChangeLinearEquiv F K M.G K` for the identification of the Lie
algebra of `extG M.G` over `K` with the geometric Lie algebra
`Additive (lieKernel M.G K)`, `Ad(g)` for `adjoint M.G K g`, and
`dψ⁻¹ = Lie.targetMapLinear ψ.inv K`.

- `Chart.modelWeight E c = M.L.weight.symm (E.wt c)`: the model weights read in the
  character lattice `D.X` of the based datum.
- `Chart.modelMap H ψ`: the `K`-linear map `z ↦ H.lieMat K (dψ⁻¹ (κ⁻¹ (Ad(M.g⁻¹) z)))`
  from the geometric Lie algebra to `n × n` matrices. It undoes the conjugator `M.g` of
  the chart, passes to the model through `ψ`, and takes the matrix of the derivative of
  the embedding `H.i` (`ChevGroup.lieMat`, module
  `Langlands.GroupScheme.SplitExistence.LieMatrix`).
- `Chart.modelRoot H ψ a = H.lieMat K (dψ⁻¹ (M.raw a))`: the model matrix of the root
  vector of `a`.
- `Chart.matrixRealizationOfModel H ψ τ hsq hτ hint` and
  `Chart.matrixRealizationOfChevalley H hint` (the case `ψ`, `τ` from
  `S.chevalleyIso H`): the matrix coordinates with weights `modelWeight E`, map
  `modelMap H ψ` and root matrices `modelRoot H ψ`, where `hint` states
  `0 ≤ ord (modelRoot H ψ a c c')` for all `a`, `c`, `c'`.
- `IntegralModelStatement`: for every chart `M` built from words (`Chart.FromWords`)
  there are Chevalley data `E` on the based root datum of `S` and a Chevalley group
  `H : E.ChevGroup K` such that every entry of `modelRoot H (S.chevalleyIso H).groupIso a`
  has nonnegative valuation.

## Results

- `Chart.adjoint_inv_adjoint`: `Ad(M.g⁻¹) (Ad(M.g) z) = z`, since `adjoint` is
  multiplicative.
- `Chart.modelWeight_span`: the model weights span `D.X` over `ℤ`, because the weights
  `E.wt` generate `characterLattice S.torus` (`ChevalleyData.closure_range_wt`) and
  `M.L.weight` is a linear equivalence.
- `Chart.modelMap_root`: `modelMap H ψ (Ad(M.g) (κ (M.raw a))) = modelRoot H ψ a`.
- `Chart.model_toralVector`: for a tangent vector `ξ` of `S.torus`, the model matrix of
  the toral vector `toralVector S ξ` is diagonal with entries the derivatives of the
  model weights `E.wt c` along `ξ`. By `torusTransport_inverse_square` and
  `ChevGroup.t_comp`, the composite `S.inclusion ≫ ψ.inv ≫ H.i` equals
  `groupHom τ.inv ≫ E.torusToGL K`; `ChevGroup.lieMat_apply`,
  `affinePointsEquiv_torusToGL` and `characterValue_charOf` (module
  `Langlands.GroupScheme.SplitExistence.TorusWeights`) compute the matrix, and `hτ`
  identifies the characters.
- `Chart.modelMap_toral`: `modelMap H ψ (M.expand (Y, 0))` is the diagonal matrix of the
  values `Y (modelWeight E c)`. The field `M.toral Y` writes `M.expand (Y, 0)` as
  `Ad(M.g) (κ (toralVector S ξ))` with `ξ` a toral tangent of `M.L.coordinates Y`, and
  `LeviCoordinates.coordinates_apply` evaluates the coordinates on the weights.
- `Chart.modelMap_expand`: `modelMap H ψ (M.expand (Y, z))` equals
  `diag (Y (modelWeight E c))_c + Σ_a z a • modelRoot H ψ a`, by linearity, the field
  `M.roots`, `modelMap_toral` and `modelMap_root`.
- `Chart.modelRoot_support`: if the entry of `modelRoot H ψ a` at `(c, c')` is nonzero,
  then `modelWeight E c = modelWeight E c' + root a`. The field `M.mem a` places
  `M.raw a` in the weight space of the root; `lieKernelHomLinear_mem_weightSpace_transport_iff`
  (module `Langlands.GroupScheme.Rational.CrossTorusLieTransport`) with `hsq` and `hτ`
  moves it to the weight space of the model torus, and
  `ChevGroup.isWeightMatrix_of_mem_weightSpace` gives `E.wt c - E.wt c'` equal to the
  root.
- `Chart.modelMap_conjugate`: for a geometric point `g`, the matrix `Q` of the model
  point `ψ⁻¹ (M.g⁻¹ g M.g)` under `H.i` satisfies
  `modelMap H ψ (Ad(g) z) = Q * modelMap H ψ z * Q⁻¹`. It combines
  `Ad(M.g⁻¹) Ad(g) = Ad(M.g⁻¹ g M.g) Ad(M.g⁻¹)`,
  `Lie.kernelBaseChangeLinearEquiv_adjoint` (module `Langlands.GroupScheme.Lie.BaseChange`),
  `SplitExistence.targetMapLinear_adjoint` and `ChevGroup.lieMat_adjoint`.
- `matrixRealization_of_integralModel`: `IntegralModelStatement` implies
  `MatrixRealizationStatement`, with index type `Fin E.n`.
- `orbitDepth_of_integralModel`: `IntegralModelStatement` implies
  `OrbitDepthStatement`, through `orbitDepth_of_matrixRealization`.

This is the classical setting of a split reductive group with a faithful representation
in which a split maximal torus acts diagonally: toral elements act by their weights, root
vectors move a weight space to the one shifted by the root, and the adjoint action is
conjugation by the image of the point.
