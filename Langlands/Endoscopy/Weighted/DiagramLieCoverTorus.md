# Toral tangent vectors along a pinned maximal torus

Module `Langlands.Endoscopy.Weighted.DiagramLieCoverTorus` attaches a geometric Lie
element of `G` to each toral point of a Galois pinning and proves the first assertion of
`Langlands.Endoscopy.Weighted.DiagramLieCoverStatement` (module
`Langlands.Endoscopy.Weighted.DiagramLieCover`) as `central_iff`. All declarations are in
the namespace `Langlands.Endoscopy.Weighted.DiagramLieCoverTorus`; it builds on the
coordinates `StableToralClassProof.coord` of tangent vectors of a split torus (the
`ε`-coefficients of the character values) from module
`Langlands.Endoscopy.Weighted.StableToralClassProof`.

Throughout, `F` is a field, `K` an `F`-algebra field, `G` an affine group scheme over `F`
and `d` a Galois pinning of `G` with split maximal torus `T` of `G_K`.

## Coordinates (section `Coord`, any field `k` and split torus `T`)

`cv_fst`: the value of a character on a dual-number kernel point has first component `1`.
Hence `coord` is additive (`coord_mul`) and `K`-homogeneous for the scaling
`lieKernelScale` (`coord_scale`).

## The Lie vector of a toral point

- `tangent d X` is the tangent vector of `T` with coordinates `X`
  (`StableToralClassProof.exists_coord`, unique by `coord_injective`; `coord_tangent`,
  `tangent_eq`).
- `vec d : ToralPoint (pinningDatum d) K →ₗ[K] Additive (lieKernel G K)` sends `X` to the
  toral vector `toralVector` of `tangent d X`, transported to the dual-number kernel of `G`
  over `K` by `Lie.kernelBaseChangeLinearEquiv`. Linearity follows from `coord_mul`,
  `coord_scale` and the multiplicativity of `Lie.targetMap` (`toralVector_mul`,
  `toralVector_scale`); `vec_eq` computes `vec` on any tangent vector with the right
  coordinates.
- `mem_iff_vec`: a rational element `Y` lies in `stableToralClass d X` exactly when the
  base change of `Y` is conjugate under `G(K)` to `vec d X` (a reformulation of
  `StableToralClassProof.mem_iff`).
- `vec_cocharacter`: on the toral point `1 ⊗ y` of a cocharacter `y`, `vec` is the image of
  the tangent vector `Lie.cocharacterTangent y` of `y` at the identity
  (`Lie.characterValue_cocharacterTangent_snd` and the pairing condition of the pinning).

## Central toral points

- `isCentral_cocharacter`: a cocharacter `z` in `centralLattice` (killed by every root)
  gives a central homomorphism `𝔾ₘ → G_K`. This is `rootAnnihilatorCentrality` applied to
  the split maximal torus, whose relative roots are the roots of the pinning.
- `adjoint_central_tangent`, `adjoint_vec_central`: the adjoint action of every geometric
  point fixes the tangent vector of such a `z`, because the infinitesimal point of
  `𝔾ₘ` maps into the centre and therefore commutes with the constant point (`adjoint_val`,
  `commute_of_mem_center`); the second statement transports this from `G_K` to `G` with
  `Lie.kernelBaseChangeLinearEquiv_adjoint`.
- `adjoint_vec_centralVector`: by linearity (`DiagramCentersProof.tensor_ext`) the
  adjoint action of `G(K)` fixes `vec d (diagramCentralVector d y)` for every
  `y ∈ DiagramCenter K (pinningDatum d)`.

## The first assertion

`central_iff` (with `F` of characteristic zero, `K` an algebraic closure of `F` and `G`
locally of finite type): the central class `diagramCentralVector d y` is Galois fixed
(`IsFixedToralClass`) iff there is exactly one rational `Z` with
`IsDiagramCentralLie d y Z`.

- Forward. Let `W = vec d (diagramCentralVector d y)`. For each `σ ∈ Aut(K/F)`,
  `StableToralClassProof.galois_conj_of_fixed` gives `g` with `Ad(g)(σ W) = W`; since `W`
  is fixed by the adjoint action, `σ W = W`. Galois descent on dual-number kernels
  (`Lie.exists_lieKernelMapLinear_eq_of_fixed`) yields a rational `Z` with base change
  `W`. It lies in the class (take `g = 1` in `mem_iff_vec`) and its base change is fixed
  by the adjoint action. Any other such `Z'` has base change conjugate to `W`, hence
  equal to `W`, and `Z' = Z` by injectivity of base change
  (`Lie.lieKernelMapLinear_base_injective`).
- Backward. A rational element in the class makes the class fixed
  (`StableToralClassProof.fixed_of_mem`).
