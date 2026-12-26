# Geometric points of base-changed group schemes

The module `Langlands.Endoscopy.Weighted.DiagramExistencePoints` collects
elementary identities in groups and statements reducing questions about base
changed group schemes to their geometric points. They are used in the
construction of rational diagrams for regular matching pairs.

## Group identities

For a group `M`, in the namespace `Langlands.Endoscopy.Weighted.DiagramExistence`:

- `conj_twist_eq`: if `A x' A⁻¹ = x` and `B x' B⁻¹ = x`, then
  `(B A⁻¹) x (B A⁻¹)⁻¹ = x`, written as `B * A⁻¹ * x * A * B⁻¹ = x`.
- `conj_central_mul`: if `z` is central (`z v = v z` for all `v`), then
  `(z y) v (z y)⁻¹ = y v y⁻¹`.
- `smul_central`: if a group `Γ` acts on `M` by group automorphisms
  (`MulDistribMulAction`) and `z` is central, then `σ • z` is central.
- `inv_central`: the inverse of a central element is central.
- `conj_twist_central`: for central `z` and `σ ∈ Γ`, the twisting element
  `(z y) σ(z y)⁻¹` induces the same conjugation as `y σ(y)⁻¹`.

Proofs: the first, second and fourth are direct computations (Lean's `group`
tactic after one rewrite by the hypothesis); `smul_central` applies `σ` to
the identity `z (σ⁻¹ • v) = (σ⁻¹ • v) z`; `conj_twist_central` expands
`σ • (z y) = σ(z) σ(y)` and removes the central factors `z` and `σ(z)⁻¹` with
`conj_central_mul`.

## Points of base changes

Let `F ⊆ K` be fields, write `𝔹` for base change along `Spec K → Spec F`, and
for a group scheme `X` over `F` let `X(K)` be its points
`X.affinePoints (CommAlgCat.of F K)`. For a homomorphism
`φ : 𝔹 X ⟶ 𝔹 Y` over `K`, `diagramExtensionPoints φ : X(K) → Y(K)` is the
induced map on `K`-points.

- `hom_ext_of_points`: if `K` is algebraically closed, `X` is smooth over
  `F` and `Y` is affine over `F`, then two homomorphisms `φ ψ : 𝔹 X ⟶ 𝔹 Y`
  that induce the same map `X(K) → Y(K)` are equal.

  Proof: `𝔹 X` is smooth over the field `K`, hence reduced, and `𝔹 Y` is
  affine over `K`; the Library's `hom_ext_rationalPoints` then says that maps
  out of a reduced scheme to an affine scheme over an algebraically closed
  field are determined by their rational points. The `K`-points of `𝔹 X`
  are identified with `X(K)` by `TransferFactor.basePoints`, compatibly with
  composition (`DiagramGeometricClassProof.basePoints_comp`).

- `diagramExtensionPoints_innerIso`: for `m ∈ G(K)`, the inner automorphism of
  `𝔹 G` by the point corresponding to `m` acts on `G(K)` as `x ↦ m x m⁻¹`.
  Proof: rewrite with `DiagramGeometricClassProof.diagramExtensionPoints_apply`
  and `TransferFactor.basePoints_comp_innerIso`.

- `range_le_of_points`: let `K` be algebraically closed, `i : A ⟶ G` a
  homomorphism from a smooth group `A`, and `j : C ⟶ G` a closed subgroup
  (`IsClosedSubgroup j`), all over `F`. If every point `i(x)`, `x ∈ A(K)`, is
  of the form `j(y)` with `y ∈ C(K)`, then the image subgroup functor of `i`
  is contained in that of `j`.

  Proof: `K/F` is fpqc (`fieldExtension_fpqc`), so by
  `SubgroupFunctor.le_range_of_baseChange_le` it suffices to prove the
  containment after base change to `K`, where the images are the images of the
  base-changed homomorphisms (`SubgroupFunctor.range_baseChangeHom`). Over the
  algebraically closed field `K`, with `𝔹 A` smooth and hence reduced and
  `𝔹 j` a closed subgroup, `SubgroupFunctor.range_le_of_algClosed_points`
  reduces the containment to `K`-points, which is the hypothesis after the
  identification `TransferFactor.basePoints_comp_baseChange`.
