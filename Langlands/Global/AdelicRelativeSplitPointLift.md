# Relative split points as points of the positive split component

Module `Langlands.Global.AdelicRelativeSplitPointLift`, namespace
`Langlands.Global.StandardParabolicFamily`. The statements are internal.

## Setting

Let `fam` be a standard parabolic family of a connected reductive group `G` over a number field
`F`, with maximal split torus `T`, and let `I ≤ Q` be standard indices, so that `P_I ⊆ P_Q`. The
Levi component `M_Q` carries the intrinsic standard family `fam.intrinsicStandardFamily Q`, in
which `P_I ∩ M_Q` is the standard parabolic subgroup of index
`L = fam.intrinsicStandardIndex Q I _`, with Levi component isomorphic to `M_I`.

The relative positive split component of `P_I ∩ M_Q` (`relativePositiveSubgroup`) consists of the
positive points `b` of the split component of `P_I ∩ M_Q` whose image in `M_Q(𝔸)` has norm one. It
has the coroot coordinates `y(b)` (`relativeSplitCoordinatesEquiv`), and the height of `b` is the
relative split vector `v(y(b)) ∈ 𝔞_0` (`relativeSplitVector`). In the notation of Lapid, *On
Arthur's asymptotic inner product formula of truncated Eisenstein series* (2011), §2, printed
p.311 (the decomposition `M(𝔸) = M(𝔸)¹ × A_M` and the map `H_P`), with `R = P_I`, these are the
points of `A_R ∩ M_Q(𝔸)¹`, and `v(y(b)) ∈ 𝔞_R^Q`.

## Results

* `exists_positiveSplitComponent_of_mem_rootAnnihilator`. For every real cocharacter `v ∈ 𝔞_R`
  (`rootAnnihilator fam.T R.1`: `v` is annihilated by the simple roots of `M_R`) there are a point
  `a` of the positive split component `A_R` (`positiveSplitComponent`) and a positive point `t` of
  the maximal split torus (`PositiveRealTorus.intrinsicSubgroup`) with the same image in `G(𝔸)`,
  such that the logarithm of `t` is the functional of `v`.

  Proof: the split component `A_R` maps to `T` by a homomorphism whose real cocharacter image is
  `𝔞_R` (`standardLeviCentralDirections`); choose `w` with image `v` and a positive point of
  `A_R(𝔸)` with logarithm `w` (`PositiveRealTorus.exists_characterLog_eq`).

* `exists_positiveSplitComponent_relativeSplitPoint`. Let `b` be a point of the relative positive
  split component of `P_I ∩ M_Q`. There are a point `x_b` of the positive split component `A_I` and
  a positive point `t` of the maximal split torus such that

  1. the image of `x_b` in `G(𝔸)` is the image of `b` under `M_L(𝔸) → M_Q(𝔸) → G(𝔸)`;
  2. it is also the image of `t`;
  3. the logarithm of `t` is the functional of `v(y(b))`;
  4. `v(y(b)) ∈ 𝔞_I`;
  5. `|x_b^{ρ_I}|² · δ_{P_I ∩ M_Q}(b)^{-1} = 1`, where `x^{ρ_I}` is `halfModulus` and
     `δ_{P_I ∩ M_Q}(b)^{-1}` is `ParabolicIwasawaMeasure.inverseModulus`, the density of the
     relative Iwasawa coordinates (`relativePositiveDensity`).

  Proof. The point `b` is the image of a positive point `t` of `T(𝔸)` with logarithm the
  functional of `v(y(b))` (`exists_torusPoint_relativeSplitAdelicPoint`), and the roots of
  `Δ_0^I` vanish on `v(y(b))` (`eval_relativeSplitVector`). The previous item gives `x_b ∈ A_I` and
  a positive point `t'` with the same logarithm; a positive point of a split torus is determined by
  its logarithm (`PositiveRealTorus.eq_of_characterLog_eq`), so `t' = t`. For 5, at points of
  `P_I`, `P_Q` and `P_I ∩ M_Q` with the same image in `G(𝔸)` the half-modulus of `P_I` is the
  product of those of `P_Q` and of `P_I ∩ M_Q` (`nestedIntrinsicHalfModulus`); the half-modulus of
  `P_Q` is trivial at the image of `b`, which has norm one in `M_Q(𝔸)`
  (`InducedInnerProductIntegrable.parameterPower_map_of_mem_normOne`); and
  `δ_{P_I ∩ M_Q}^{-1}` is the inverse square of the absolute value of the half-modulus
  (`inv_norm_halfModulus_sq`).

## Use

The module `Langlands.Global.AdelicLeviPairingSquareIntegrableKernel` uses the points `x_b` to
evaluate, on the relative split component, functions of the positive split component `A_R` with
known exponents; property 5 cancels the modular density of the Siegel coordinates against the
shift `ρ_R` of the exponents of constant terms.
