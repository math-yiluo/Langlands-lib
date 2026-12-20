# Proof of `GeometricFixedCosetStatement`

Lean module: `Langlands.Endoscopy.Weighted.GeometricFixedCosetProof`.
`geometricFixedCoset : GeometricFixedCosetStatement` proves the statement of
`Langlands.Endoscopy.Weighted.GeometricFixedCoset`: for a nonarchimedean local
field `F` of characteristic zero, the closed reductive model `N` of the neutral
fixed group `D` satisfies `unramifiedUnit N = (unramifiedUnit M).comap j`, and
every `x ∈ G(F^sep)` with `x⁻¹ α(x) ∈ unramifiedUnit M` is `j(d) k` with
`d ∈ D(F^sep)` and `k ∈ unramifiedUnit M`.

Write `O = fixedFieldIntegers F` for the integers of `F^nr`, and
`φ = M.genericPointMulEquiv (SeparableClosure F)` for the multiplicative
identification of `G(F^sep)` with the points of the model group with values in
`F^sep` (module `GenericPointGroup`).

## Lemmas

- `unramifiedIntegersToSepClosure F : O →ₐ[𝒪[F]] F^sep`, the inclusion, which
  is injective.
- `mem_unramifiedUnit_iff`: `g ∈ unramifiedUnit M` exactly when `φ(g)` is the
  image of a point of `M.group` with values in `O`. The model
  `M.baseChangeUnramified` is `M.baseChange O F^nr`, its coefficient integral
  points are described by `mem_baseChange_coefficientIntegralPoints_iff`, and
  `genericPointMulEquiv_affinePointMap` transports them from `F^nr` to
  `F^sep`.
- `unramifiedUnit_eq_comap`: the intersection equality. By naturality of the
  comparison for `e`, a point `d` of `D` lies in the right-hand side when the
  image of `φ_N(d)` under `e` comes from `O`. Since `e` is a closed immersion
  and `O → F^sep` is injective, that integral point factors through `N`
  (`Lie.exists_comp_eq_of_affineMap`), and `e` is a monomorphism.
- `exists_finite_unramified_point`: a point of an affine group of finite type
  with values in `F^sep` is the image of a point with values in a finite
  extension `E` of `F^nr` in `F^sep`, generated over `F^nr` by the images of
  finitely many generators of the coordinate algebra.
- `exists_mul_unramifiedUnit`: the factorization. Write the defect of `x` as the
  image of a point `c` of `M.group` with values in `O`. Choose `E` and
  `x_E ∈ G(E)` with image `x`; the defect of `x_E` is the image of `c` in
  `M.group(E)`, by injectivity of `E → F^sep`. The valuation ring `O_E` of `E`
  is a strictly Henselian discrete valuation ring with the residue field of `O`
  (module `OverUnramifiedIntegers`), and `O` is Henselian and Noetherian. So
  `exists_eq_mul_of_defect` (module `GeometricFixedCosetLocal`), with
  `R₀ = 𝒪[F]`, `R = O`, `R' = O_E` and `K' = E`, gives `x_E = j(d) k` with
  `k` the image of a point of `M.group` with values in `O`. Its image in
  `G(F^sep)` lies in `unramifiedUnit M` by `mem_unramifiedUnit_iff`, and
  `x = j(d) k` after extending coefficients to `F^sep`.

The order `m` is a unit of `𝒪[F]` because it is prime to the residue
characteristic (`isUnit_natCast_of_coprime_residueChar`).

## Mathematical origin

The factorization is the geometric step (1) of the proof of Lemma 5.7(i) of
J.-L. Waldspurger, *L'endoscopie tordue n'est pas si tordue, intégrales
orbitales* (manuscript dated 15 May 2006, pp. 65–66), for points of `G` over
`F^sep` with a defect in the unramified integral group, as described on the
page of `GeometricFixedCoset`. The proof first factors over a finite extension
of `F^nr` with the strictly Henselian fixed-coset statement
`HenselianFixedCosetStatement`, then moves the integral factor to `O` by
Henselian lifting of a twisted fixed point (module `TwistedFixedLift`) and
absorbs the difference into `D` through the relative identity component of the
fixed subgroup of the model (module `FixedResidueNeutral`).
