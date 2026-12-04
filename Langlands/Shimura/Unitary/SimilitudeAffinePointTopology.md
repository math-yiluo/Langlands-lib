# The affine point topology of the similitude group scheme

Let `A` be a finite-dimensional algebra over a field `k`, with a basis
`b` indexed by a finite type `κ`, and let `σ` be an involution of `A`.
The similitude group scheme `SchemeModel.groupScheme b σ` is the affine
group scheme whose points over a commutative `k`-algebra `S` are the
similitudes `σ.Points S`: pairs `(g, c)` of a unit `g` of `S ⊗_k A` and a
unit `c` of `S` with `g σ(g) = c`. The comparison of points is the
multiplicative equivalence `affinePointsEquiv b σ S`.

When `S` is a topological ring, the affine points carry the topology
induced by evaluating all regular functions of the coordinate ring
(`GroupScheme.affinePointsTopologicalSpace`), while `σ.Points S` carries
the subspace topology of `(S ⊗_k A)ˣ × Sˣ`, where `S ⊗_k A` has the module
topology over `S` and each unit group carries the topology of the pair of
an element and its inverse. `affinePointsContinuousEquiv b σ S` states
that these two topologies agree: it is the equivalence
`affinePointsEquiv b σ S` as an isomorphism of topological groups.

## Proof

`affinePointEvaluation_symm` computes the evaluation of a regular
function at the point classified by a similitude `g`: it is the value of
the classifying algebra map `σ.similitudeHom b g` of the coordinate ring.
This follows from the naturality of the point comparison
(`affinePointsEquiv_map` for corepresented functors) and of the global
sections of a spectrum (`Scheme.ΓSpecIso_naturality`).

The coordinate ring is a quotient of the polynomial ring in the
variables `SimilitudeVariable κ`: the `κ` coordinates of `g` in the basis
`b`, the `κ` coordinates of `g⁻¹`, the multiplier `c`, and `c⁻¹`.
`affinePointEvaluation_variableFunction` shows that evaluation of the
regular function of a variable gives the corresponding coordinate
`σ.similitudeValues b g v`.

For continuity of the forward map, each coordinate of `g`, of `g⁻¹`, of
`c` and of `c⁻¹` is evaluation of a regular function, hence continuous.
The element `g` and its inverse are recovered from their coordinates by
the linear map `(κ → S) → S ⊗_k A` of the basis
`Algebra.TensorProduct.basis S b`, which is continuous for the module
topology (`continuous_ofCoordinates`). This gives continuity into both
unit groups and hence into `σ.Points S`.

For continuity of the inverse map, it suffices to check that each
regular function evaluates continuously
(`GroupScheme.continuous_affinePoints_iff`). A regular function is the
image of a polynomial `p` over `k` in the variables. By the first step,
its value at the point of `g` is the evaluation of `p`, with coefficients
mapped to `S`, at the coordinates `σ.similitudeValues b g`. These
coordinates are continuous functions of `g` (`continuous_similitudeValues`),
since coordinate functionals are continuous for the module topology and
the value maps of the unit groups are continuous; polynomial evaluation
is continuous (`MvPolynomial.continuous_eval`).

The argument follows the proof of `affinePointsContinuousEquiv` for the
units of a finite algebra in `Langlands.GroupScheme.FiniteAlgebraUnitPointTopology`,
with the polynomial presentation of the similitude coordinate ring in
`Langlands.Shimura.Unitary.SimilitudeCoordinates` in place of the
determinant-open presentation.
