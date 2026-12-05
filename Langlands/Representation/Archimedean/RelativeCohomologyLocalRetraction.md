# Injectivity on relative cohomology from retractions on single cocycles

The module `Langlands.Representation.Archimedean.RelativeCohomologyLocalRetraction` contains
three small results about relative Lie algebra cohomology `H^q(𝔤, K; V)` of a Harish-Chandra
pair `P` (`HarishChandraPair K L`), and about algebraic orthogonal complements.

## Tensor products of coefficient intertwiners

- `tensorMapCoefficientIntertwiners f g` is the tensor product `f ⊗ g` of two coefficient
  intertwiners `f : V₁ → V₂` and `g : W₁ → W₂`. A coefficient intertwiner commutes with the
  group actions and the Lie actions (`coefficientIntertwiners`). On `V ⊗ W` the group acts by
  `ρ.tprod σ` and the Lie algebra acts by `lieTensorRepresentation π τ`, so
  `X(v ⊗ w) = Xv ⊗ w + v ⊗ Xw`. Both actions commute with `f ⊗ g`, as one checks on pure
  tensors. `tensorMapCoefficientIntertwiners_coe` states that the underlying linear map is
  `TensorProduct.map f g`.

## Injectivity from retractions

- `cohomologyMap_injective_of_cocycle_retractions`: let `f : V₁ → V₂` be a coefficient
  intertwiner. Suppose that for every `q`-cocycle `c` with coefficients in `V₁` there is a
  coefficient intertwiner `r : V₂ → V₁` with `r (f (c x)) = c x` for every argument `x`. Then
  the induced map `P.cohomologyMap f q` on `H^q` is injective.

  The retraction may depend on the cocycle. Suppose `f ∘ c` is a coboundary. For `q = 0`
  this means `f ∘ c = 0`, and then `c = r ∘ f ∘ c = 0`. For `q + 1` it means `f ∘ c = d b` for
  a cochain `b`. Then `r ∘ b` is a cochain (`compAlternatingMap_mem_cochains`). Postcomposition
  with `r` commutes with the Chevalley–Eilenberg differential
  (`chevalleyEilenbergDifferential_compAlternatingMap`), so `d (r ∘ b) = r ∘ f ∘ c = c`.

## Orthogonal complements with finite intersections

- `GKModuleOrthogonal.isCompl_orth_of_finite_inf_polynomialKernels` is a variant of the
  Library's `isCompl_orth_of_finite_polynomialKernels`. Let `B` be a sesquilinear form on `V`
  with `B(v, v) = 0 ⇒ v = 0`, and let `T` be an operator with `B(Tx, y) = B(x, Ty)`. Suppose
  every vector is killed by a monic polynomial in `T`. Let `U` be a `T`-invariant subspace such
  that `U ∩ ker p(T)` is finite-dimensional for every monic `p`. Then `U` and its algebraic
  orthogonal `orth B U` are complementary. The kernels `ker p(T)` themselves may be
  infinite-dimensional.

  The proof follows the Library's argument, which uses the kernels only through the
  finite-dimensional spaces `U ∩ ker p(T)`. A vector `v` killed by `p(T)` has an orthogonal projection `u`
  onto the finite-dimensional space `S = U ∩ ker p(T)` (`orthProj`). The difference `v − u` is
  again killed by `p(T)`. To see that it is orthogonal to `w ∈ U` killed by `q(T)`, let `P'` be
  the orthogonal projection onto `S' = U ∩ ker q(T)`. The space `S'` is `T`-invariant, and `T`
  is self-adjoint, so `P'` commutes with `T` (`orthProj_unique`). Hence `b = P'(v − u)` lies
  in `S`. Here `orth B S` consists of the `x` with `B(x, y) = 0` for every `y ∈ S`; this
  relation need not be symmetric, so the order of the arguments matters. Write `a = v − u`.
  Since `a ∈ orth B S` and `b ∈ S`, `B(a, b) = 0`. Since `a − b ∈ orth B S'` and `b ∈ S'`,
  `B(a − b, b) = 0`. Subtracting the two equalities gives `B(b, b) = 0`, so `b = 0`. Then
  `a = a − b` lies in `orth B S'`, so `B(v − u, w) = 0`.

## Provenance

The retraction criterion is the elementary argument that a map of complexes with a left
inverse on a subcomplex containing a given cocycle cannot kill its class. Borel and Wallach,
*Continuous cohomology, discrete subgroups, and representations of reductive groups* (2nd ed.,
2000), I.1.1–1.2 (printed pp. 7–8), supply the Chevalley–Eilenberg differential and the
underlying relative cochains: alternating maps that vanish when an argument lies in `𝔨` and are
`𝔨`-equivariant. The Library's `HarishChandraPair.cochains` imposes, in addition, equivariance
under the whole group `K`, which can change the cohomology when `K` is disconnected.
Postcomposition with a coefficient intertwiner preserves all of these conditions
(`compAlternatingMap_mem_cochains`) and commutes with the differential, so it acts on the
Library's complex.
The complement statement adapts the finite-kernel argument of the Library module
`GKModuleFiniteKernelComplements`. It is used when the ambient polynomial kernels are
infinite-dimensional but their intersections with an invariant subspace of interest are not.
