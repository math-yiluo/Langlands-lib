# The compact-height packet pairing with its spectral coordinates

Module `Langlands.Global.AdelicCompactHeightWavePacketGramCoordinates` restates the Gram identity
for compact-height cuspidal Eisenstein packets of a standard parabolic family so that the
spectral coordinates of the target parabolic, and their relation to the relative split group,
stay visible. It also shows that these coordinates exhaust the relative parameter space.

## Setting

`fam` is a standard parabolic family of a group scheme `G` over a number field `F`, `I` and `J`
are standard indices, and `P = fam.P J` with Levi `M = fam.M J`. The relative positive subgroup
`B = relativePositiveSubgroup (l ≫ p) (fam.a J)` is the part of the positive split component of
`M` that has norm one in `G`; its points act on `P` through `relativeParabolicSplitPoint`
(`relP`). For a real parameter `μ ∈ X^*(P) ⊗ ℝ` and `b ∈ B`, the number
`realParameterPairing F P μ (characterLog F P (relP b))` is `⟨μ, H_P(b)⟩`, the pairing of `μ`
with the logarithmic height of `b`. `relativeParameterSpace p` is the subspace of real
parameters vanishing on the heights of the points of `P` that lie in the canonical split centre
of `G`. Spectral coordinates are linear maps `eJ : ℝ^{nJ} → X^*(P) ⊗ ℝ`; the packet
`compactHeightWavePacket ψ eJ σJ fJ` is defined with them.

## Main declarations

- `IsRelativeSplitDual eJ xJ` (a `Prop`-valued definition, for a linear map
  `eJ : ℝ^{nJ} → X^*(P) ⊗ ℝ` and a map `xJ : B → EuclideanSpace ℝ (Fin nJ)`): for all `b ∈ B`
  and `u ∈ ℝ^{nJ}`, `⟨eJ u, H_P(b)⟩ = ⟪u, xJ b⟫`, that is,
  `realParameterPairing F P (eJ u) (characterLog F P (relP b))` equals the Euclidean inner
  product of `u` (as a vector of `EuclideanSpace ℝ (Fin nJ)`) with `xJ b`.
- `exists_eq_of_relativeSplitDual`: let `rJ : Fin nJ ≃ fam.relativeSimpleRoots J`, let
  `eJ : ℝ^{nJ} → X^*(P) ⊗ ℝ` be linear with values in `relativeParameterSpace p`, and let
  `xJ : B → EuclideanSpace ℝ (Fin nJ)` be surjective with `IsRelativeSplitDual eJ xJ`
  (`hDual`). Then every `μ ∈ relativeParameterSpace p` equals `eJ u` for some `u`.
- `exists_integral_compactHeightWavePacketGram_coordinates`: under exactly the hypotheses of
  `exists_integral_compactHeightWavePacketGram` (module
  `Langlands.Global.AdelicCompactHeightWavePacketGram`), there are spectral coordinates `eJ`, a
  homeomorphism `xJ : B ≃ₜ EuclideanSpace ℝ (Fin nJ)` and all the data of that theorem (the
  Weyl representatives `n w`, conjugations `c w`, retractions `ret w`, regularity radii `RI`,
  `RJ` and the positive constant `cJ`) such that
  1. every `eJ u` lies in `relativeParameterSpace p`;
  2. `IsRelativeSplitDual eJ xJ`, that is, `⟨eJ u, H_P(b)⟩ = ⟪u, xJ b⟫` for all `b ∈ B` and
     `u`;
  3. the remaining conclusions are those of `exists_integral_compactHeightWavePacketGram`: the
     Weyl index bijection with `LeviMatchingWeylIndex I J`, the Weyl conjugation property, the
     retraction property, `0 < cJ`, and, for regular base parameters `eI σI`, `eJ σJ` and
     smooth compactly supported profiles `fI`, `fJ`, the integrability of the product of the
     packets `compactHeightWavePacket ψ eJ σJ fJ` and `conj (compactHeightWavePacket φ eI σI fI)`
     on the norm-one rational quotient and the formula for its integral as `∫_K` of a finite
     Weyl sum of `∫_t` of the conjugated source coefficient times `cJ` times the Fourier–Laplace
     transform of `fJ` at the negative conjugate of the Weyl-transformed parameter in relative
     coroot coordinates, times the conjugated Levi pairing of the intertwining operator with `ψ`.

## Use

The theorem `exists_integral_compactHeightWavePacketGram` asserts the existence of some
coordinates `eJ` for which the identity holds and records about them only clause 1. A packet
built from given data, for example from heights in coordinates adapted to a particular group,
can only be compared with `compactHeightWavePacket ψ eJ σJ fJ` when the relation between `eJ`
and the heights of `B` is known. Clause 2 supplies this relation. Together with clause 1 and
`exists_eq_of_relativeSplitDual`, it shows that any parameter in `relativeParameterSpace p`,
such as a combination of rational characters of `P` that is trivial on the canonical split
centre of `G`, is `eJ u` for some `u`, and the height coordinate `xJ b` determines the heights
`⟨μ, H_P(b)⟩` of all such `μ`.

## Proofs

`exists_eq_of_relativeSplitDual`: the map `eJ`, viewed with values in
`relativeParameterSpace p`, is injective, since `eJ u = 0` gives `⟪u, xJ b⟫ = 0` for all `b`,
hence `u = 0` by surjectivity of `xJ`. Its source and target have the same finite dimension: the
chart `fam.relativeSpectralCorootChart J` identifies `relativeParameterSpace p` with
`ℝ^{relativeSimpleRoots J}`, and `rJ` matches this with `ℝ^{nJ}`. An injective linear map
between spaces of equal finite dimension is surjective.

`exists_integral_compactHeightWavePacketGram_coordinates`: the proof is that of
`exists_integral_compactHeightWavePacketGram`, line for line, except for the final packaging of
the existential. Both proofs obtain the coordinates `eJ`, the homeomorphism `xJ` and the
duality between them together from `exists_relativeSplitHeightTransform`.
`exists_integral_compactHeightWavePacketGram` returns `eJ` in its conclusion; the coordinate
version additionally returns `xJ` and its duality `IsRelativeSplitDual eJ xJ` with `eJ`. The
convergence and unfolding steps (Mellin inversion of the target section, its rational
periodization, the polynomial height majorants, uniform decay of the compact Levi cusp slices,
the cuspidal Weyl expansion and the split Fourier–Laplace formula) are unchanged.

## Sources

The integral formula is the Library analogue of the initial contour identity at the end of
§II.1 of C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), printed p. 645, with the setup on pp. 643–644
(`moeglin-waldspurger-1989-residual-spectrum`). The source works with `GL_N`, a fixed central
character and Paley–Wiener sections for fixed unitary cuspidal data, and its Weyl sum runs over
the permutations matching those data. The Library calculation is for a standard parabolic
family, with compact smooth height profiles on the norm-one quotient in the Library's Haar
normalization and the Levi-matching Weyl elements, the cuspidal inducing functions being tested
in the summands. The explicit dual coordinates `xJ` and the surjectivity statement belong to the
Library formulation.

## Target coordinates on coroots

`exists_integral_compactHeightWavePacketGram_coroot` retains `IsCorootCoordinateMap` for the target spectral chart. It uses `exists_relativeSplitHeightTransform_coroot` for the split integral, so the very same chart computes the target Laplace coefficient and pairs with the ordered relative coroots to give the input coordinates. The version `exists_integral_compactHeightWavePacketGram_coordinates` follows by forgetting the latter property.
