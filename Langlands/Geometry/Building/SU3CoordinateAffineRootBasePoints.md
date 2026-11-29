# Affine roots of a `BC₁` root system from coherent `SU_3` coordinates

This module computes the affine roots (KP Definition 6.3.4) of a KP apartment datum
whose relative roots form a non-reduced root system of type `BC₁`, i.e. are among
`{b, -b, 2b, -2b}` with `b` and `2b` roots, from coherent `SU_3` root coordinates
(`AlgebraicSU3RootCoordinates`) and a norm-calibrated valuation `w` of the coordinate
extension. It derives the two shapes of KP Corollary 3.2.6 for the affine root system
of the quasi-split `SU_3` from two properties of the values of `w`. It does not say
how these properties follow from the ramification of a particular extension `E/F`.

## Statements

* `exists_eval_eq_of_isSplitTorus`: for a split torus `S`, the evaluation of a relative
  root on the vector space `V(S)` is surjective onto `ℝ`. This holds because the root
  form of a relative root of a split torus is nonzero
  (`SpecialCompact.rootForm_ne_zero_of_split`).

* `AlgebraicSU3RootCoordinates.mem_affineRoots_coordinateOrigin_iff`: at the coordinate
  origin `C.coordinateOrigin` (the apartment point fixed by the Weyl involution, built in
  `ValuedSU3CoordinateAssembly`), an affine function `ψ` is an affine root exactly when
  its derivative is the root form of a relative root `c` and either `c = ±b` and
  `ψ(origin)` is a quotient jump value of `w`, or `c = ±2b` and `ψ(origin)` is a central
  jump value of `w` (`SU3Root.Parameters.quotientJumpValues` and `centralJumpValues`).

* `AlgebraicSU3RootCoordinates.exists_unramifiedBasePoint`: if `w` takes integer values
  on the nonzero elements of the coordinate extension and the value `1` on some element
  of the coordinate base, then some point `x₀` of the apartment has the shape of KP
  Corollary 3.2.6 (1): the affine roots are the affine functions with derivative a
  relative root and an integer value at `x₀`.

* `AlgebraicSU3RootCoordinates.exists_ramifiedBasePoint`: if `w` is a ramified quadratic
  valuation (`SU3Root.IsRamifiedQuadraticValuation`: invariant under conjugation,
  integer-valued on the coordinate base and attaining `1/2`), then some point `x₀` has the
  shape of KP Corollary 3.2.6 (2) for `b`: the affine roots are the affine functions with
  derivative `±b` and a value in `½ℤ` at `x₀`, and those with derivative `±2b` and a
  value in `½ + ℤ` at `x₀`.

## Proofs

The origin description first produces `-b` and `-2b` as relative roots: the Weyl
involution in the normalizer sends `b` to `-b` (`weylNormalizer_root`) and preserves the
relative roots (`weylAction_mapsTo_relativeRoots`). Since the character lattice of a
split torus is torsion free, `±4b` is not a relative root. With the depths at the
origin (`coordinateOrigin_depths`), `RootUnitaryCoordinates.mem_affineRoots_iff_coordinateDepthJump`
gives the quotient jump description in the directions `±b` and
`RootUnitaryCoordinates.mem_affineRoots_double_iff_centralDepthJump` the central jump
description in the directions `±2b`.

For the base points, the jump sets are computed in terms of the valuation `w`:

* in the integral case, `SU3Root.exists_maximal_traceOne_of_integer_values` gives a
  trace-one element of maximal value `m ∈ ℤ`. Let `π` be the given base element of value
  `1`; its integer powers `π^n` (`n ∈ ℤ`) have value `n`. The quotient jump values are
  `ℤ + m/2`: every value of a nonzero element is an integer, and the image of `π^n` realizes
  `n`. The central jump values are `ℤ`: the nonzero trace-zero element
  `z = SU3Root.traceZeroElement` has an integer value `d`, and for any `n ∈ ℤ` the product of
  `z` with the image of the integer power `π^(n-d)` is a nonzero trace-zero element of value
  `n`;
* in the ramified case, with `μ` the maximal value of a trace-one element (`SU3Root.mu`,
  a half-integer), the quotient jump values are `½ℤ + μ/2` and the central jump values
  are `½ + ℤ + μ` (`SU3Root.IsRamifiedQuadraticValuation.traceZero_parity` and
  `exists_traceZero_omega_eq`).

The base point is the translate of the origin by a vector `v` of `V(S)` with
`b(v) = -m/2` (resp. `-μ/2`), which exists by `exists_eval_eq_of_isSplitTorus`. A value
`ψ(origin)` with derivative `c` equals `ψ(x₀) - c(v)`, so the shift by `±m/2`,
`±m` (resp. `±μ/2`, `±μ`) moves the jump sets onto `ℤ`, resp. onto `½ℤ` and `½ + ℤ`,
since `m ∈ ℤ` and `μ ∈ ½ℤ`.

This is an internal derived consequence of the coordinate assembly and the jump-set
computations; the shapes themselves are those of KP Corollary 3.2.6.
