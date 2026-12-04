# The vanishing-cycles triangle and the system of maps on the chosen vanishing cycles

The module `Langlands.Correspondence.Laumon.VanishingCyclesTriangleProof` proves
`VanishingCyclesTriangleStatement` (of `Langlands.Correspondence.Laumon.VanishingCycles`) as the
theorem `Langlands.Henniart.Laumon.vanishingCyclesTriangle`, in every universe `u`.

For every strict chart `f : X ⟶ Spec A` with `ι : A →+* endStrictRing k`, the statement has two
parts.

1. For every commutative condensed coefficient ring `Λ` and every `K` in the derived category of
   `Λ`-modules on the pro-étale site of the strict chart, the vanishing-cycles triangle
   `Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶ Li^* K[1]` (`chartVanishingTriangle Λ f K`) is distinguished. Its long
   exact sequence of cohomology is exact at each of its three kinds of terms.
2. There are maps on the chosen vanishing cycles, `S : VanishingCyclesMaps ι f`, with
   `S.IsSystem`. The maps are functorial in the complex and carry the arithmetic action. They
   also give the coefficient comparisons and the generic-fibre comparisons `Φ(K) ⟶ Φ_a(K)`, with
   their naturality and equivariance.

## Proof

The proof term is
`vanishingCyclesTriangleReduction vanishingCyclesMaps nearbyGenericFibreComparison_spec`. It
combines three published theorems whose types are the published statements:

- `vanishingCyclesTriangleReduction` (module
  [`VanishingCyclesTriangleReduction`](VanishingCyclesTriangleReduction.md)) proves
  `VanishingCyclesTriangleReductionStatement`:
  `VanishingCyclesMapsStatement → NearbyGenericFibreComparisonStatement →
  VanishingCyclesTriangleStatement`. Part 1 of the statement is
  `chartVanishingTriangle_distinguished_exact` (module
  [`VanishingCyclesSequence`](VanishingCyclesSequence.md)), which needs neither premise. For
  part 2, the reduction keeps the functoriality, the arithmetic action and the coefficient
  comparisons given by the first premise. It chooses the generic-fibre comparisons as third
  components of morphisms between the two vanishing-cycles triangles. These morphisms lie over the
  identity of `Li^* K` and over the comparison `Ψ(K) ⟶ Ψ_a(K)`. The reduction derives
  `IsGenericCompatible` from the second premise.
- `vanishingCyclesMaps` (module [`VanishingCyclesMapsProof`](VanishingCyclesMapsProof.md)) proves
  `VanishingCyclesMapsStatement`. For every strict chart it gives maps on the chosen vanishing
  cycles that satisfy `IsFunctorial`, `IsEquivariant` and `IsCoefficientCompatible`, built from
  the mapping cone of the specialization unit on K-injective complexes.
- `nearbyGenericFibreComparison_spec` (module
  [`NearbyGenericFibreProof`](NearbyGenericFibreProof.md)) proves
  `NearbyGenericFibreComparisonStatement`. The nearby cycles are formed with the geometric
  generic point `Ω_s` and with an algebraic closure `Ω_a`. The comparison between them is
  invertible and compatible with the Galois actions, specialization and change of coefficients.

All three theorems are stated in the same universe `u` as the target, so the application type
checks without conversion. The page of the statement module
[`VanishingCycles`](VanishingCycles.md) compares the statement with its sources. These are the
triangle (1.4.2.2) of SGA 7 XIII, pp. 97–98, the definition of `RΦ` in SGA 7 XIII 2.1.1,
pp. 98–99, and the Galois action on `RΦ` in Laumon (2.4.2.1), p. 162.
