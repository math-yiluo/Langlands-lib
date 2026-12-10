# Split twisted orbital products with a prescribed centralizer measure

The module `Langlands.Shimura.Unitary.SplitOrbitalBoxProduct` (namespace
`Langlands.Shimura.KottwitzLocal`) treats a group `X` identified with a product
`(Π i, H i) × J` of finitely many factors `H i` (`i : Fin m`) and a complementary factor `J`,
with a twist `Θ` acting componentwise. The Library theorem `splitTwistedOrbital_product`
factors a twisted orbital integral on `X` of a product test function as the product of the
local twisted orbital integrals, but only for a centralizer measure on `X` and a quotient
measure that it constructs. This module removes that restriction when the twisted centralizer
of the point is commutative: for any right-invariant Haar measure `M` on the centralizer and
any quotient measure compatible with `M` and a multiple `s` of the product measure on `X`,
the orbital integral weighted by the `M`-mass of a box in the centralizer is an explicit
constant times the product of the local orbital integrals. The weighting makes the identity
independent of the scale of `M`.

## Setting

- `D : (Π i, H i) × J ≃ₜ* X` is an isomorphism of topological groups. `θ i : H i →* H i`,
  `θJ : J →* J` and `Θ : X →* X` are twists, `θ i` and `θJ` continuous, with
  `hΘ : Θ (D p) = D (piTwist θ p.1, θJ p.2)` for all `p`. The factors `H i` and `J` are
  Hausdorff, locally compact, second countable topological groups with their Borel
  σ-algebras; so is `X` in the results on boxes below.
- `twistedCentralizer Θ δ` is the subgroup `{g | g⁻¹ δ Θ(g) = δ}`, `LeftQuotient C` the
  space of cosets of a subgroup `C`, `twistedOrbitalIntegral Θ δ ν F` the integral of
  `F(x⁻¹ δ Θ(x))` over the quotient for the measure `ν`, and `IsCompatible C μ m ν` the
  Library's compatibility of a quotient measure `ν` with a measure `μ` on the group and a
  measure `m` on `C` (quotient integration formula).
- `splitProductFunction D f U x = (Π i, f i ((D.symm x).1 i)) · 1_U((D.symm x).2)`
  (Library, module `SplitOrbitalMatching`).
- In the main section, `δ ∈ X` has components `p` through `D` (`hp : D.symm δ = p`); the local
  data are stated at the components `p.1 i` and `p.2`, so that they can be given directly when
  `δ` is built from local points.

## Definitions

- `splitCentralizerValueBox D Θ δ B V` is the set of `c` in the twisted centralizer of `δ` with
  `(D.symm c).1 i ∈ B i` for all `i` and `(D.symm c).2 ∈ V`, for sets `B i ⊆ H i` and
  `V ⊆ J`.
- `massWeightedTwistedOrbitalIntegral Θ δ M Z ν F` is
  `(M Z).toReal · twistedOrbitalIntegral Θ δ ν F` for a measure `M` on the twisted
  centralizer of `δ`, a set `Z` of it, a quotient measure `ν` and `F : X → ℂ`.

## Results

- `isMulLeftInvariant_of_forall_mul_comm`: a right-invariant measure on a commutative
  multiplication is left invariant.
- `continuous_splitTwist`: `Θ` is continuous (it is `D ∘ (piTwist θ × θJ) ∘ D.symm`).
- `massWeightedTwistedOrbitalIntegral_smul`: for `c : ℝ≥0` with `c ≠ 0`,
  `massWeightedTwistedOrbitalIntegral Θ δ (c • M) Z (c⁻¹ • ν) F` equals
  `massWeightedTwistedOrbitalIntegral Θ δ M Z ν F`.

The remaining results share the following hypotheses:

- `hp : D.symm δ = p` and `hcomm`: the twisted centralizer of `δ` in `X` is commutative;
- `μ i` measures on `H i` (σ-finite, finite on compacts), `mC i` right-invariant measures on
  `twistedCentralizer (θ i) (p.1 i)` (finite on compacts, positive on open sets) and `ν i`
  quotient measures compatible with `μ i` and `mC i`;
- `μJ` a regular Haar measure on `J`, `U` a compact open subgroup of `J` with `θJ(U) ⊆ U`
  and `p.2 ∈ U`, `mJ` a regular right-invariant Haar measure on `twistedCentralizer θJ p.2`,
  `νJ` compatible with `μJ` and `mJ`, and `IsTwistedCosetCondition θJ p.2 U`;
- `M` a right-invariant Haar measure on the twisted centralizer of `δ`.

Write `C_i ∩ B i` for `Subtype.val ⁻¹' B i` in `twistedCentralizer (θ i) (p.1 i)` and
`C_J ∩ U` for `Subtype.val ⁻¹' U` in `twistedCentralizer θJ p.2`.

- `exists_scalar_splitCentralizerValueBox`: there is `c : ℝ≥0` with `0 < c` such that
  - for all measurable `B i ⊆ H i`,
    `M (splitCentralizerValueBox D Θ δ B U) = c · (Π i, mC i (C_i ∩ B i)) · mJ (C_J ∩ U)`;
  - for all `s : ℝ≥0`, every quotient measure `νM` compatible with
    `s • D_*((Π i, μ i) × μJ)` and `M`, and all `f : ∀ i, H i → ℂ`,
    `c · twistedOrbitalIntegral Θ δ νM (splitProductFunction D f U) =
    s · (Π i, twistedOrbitalIntegral (θ i) (p.1 i) (ν i) (f i)) ·
    (μJ U / mJ (C_J ∩ U)).toReal`.
- `splitTailMass_toReal_ne_zero` (needs only `θJ` continuous, `U` compact and `mJ`):
  `(mJ (C_J ∩ U)).toReal ≠ 0`.
- `measure_splitCentralizerValueBox_toReal_ne_zero`: if `mC i (C_i ∩ B i)` is nonzero and
  finite for every `i` (and the `B i` are measurable), then
  `(M (splitCentralizerValueBox D Θ δ B U)).toReal ≠ 0`.
- `massWeightedTwistedOrbitalIntegral_splitValueBox`: if `μX = s • D_*((Π i, μ i) × μJ)` and
  `νM` is compatible with `μX` and `M`, then for measurable `B i ⊆ H i` and all `f`,

  `massWeightedTwistedOrbitalIntegral Θ δ M (splitCentralizerValueBox D Θ δ B U) νM
  (splitProductFunction D f U) = s · (Π i, (mC i (C_i ∩ B i)).toReal) · (μJ U).toReal ·
  Π i, twistedOrbitalIntegral (θ i) (p.1 i) (ν i) (f i)`.

  All masses are real parts `toReal` (an infinite mass contributes `0`).

## Proofs

`massWeightedTwistedOrbitalIntegral_smul` is `twistedOrbitalIntegral_smul_measure` (Library,
module `RegularTransferMeasures`) together with `(c • M) Z = c · M Z` and `c · c⁻¹ = 1`.

For `exists_scalar_splitCentralizerValueBox`, after substituting `p = D.symm δ`,
`splitTwistedOrbital_product` provides a right-invariant measure `M'` on the centralizer,
finite on compacts and positive on open sets, and a quotient measure `ν'` compatible with
`D_*((Π i, μ i) × μJ)` and `M'`, such that the orbital integral for `ν'` of the product
function is `(Π i, TO_i) · (μJ U / mJ (C_J ∩ U)).toReal` and `M'` of every box is the product
of the local masses and the `mJ`-mass; the value box is that box for the sets `C_i ∩ B i` and
`C_J ∩ U`. By `hcomm` and `isMulLeftInvariant_of_forall_mul_comm`, `M'` is a Haar measure;
the centralizer is closed (`isClosed_twistedCentralizer`, using `continuous_splitTwist`), hence
locally compact and second countable, so Mathlib's uniqueness of Haar measure gives
`M = c • M'` with `c = haarScalarFactor M M' > 0`. This gives the box formula. For a compatible
`νM`, the Library lemma `IsCompatible.smul_eq_smul` (module `QuotientCompatibleScaling`) gives
`c • νM = s • ν'`, and with `twistedOrbitalIntegral_smul_measure`, `c · TO(νM) = s · TO(ν')`.

`splitTailMass_toReal_ne_zero`: `C_J ∩ U` is the preimage of the compact `U` under the closed
embedding of the centralizer, so its mass is finite, and it is an open set containing `1`, so
its mass is positive. `measure_splitCentralizerValueBox_toReal_ne_zero` and
`massWeightedTwistedOrbitalIntegral_splitValueBox` follow from the box formula and the orbital
identity of `exists_scalar_splitCentralizerValueBox`, cancelling `c` and `mJ (C_J ∩ U)`.

## Scope

- The twisted centralizer of `δ` in `X` is assumed commutative; the module does not show this
  for any particular group.
- The test functions on `X` are products of factor functions with the unit indicator of `U`
  on `J`.
- The identities concern one point `δ`; sums over twisted conjugacy classes are not treated
  here.

## Origin

Clozel (1991, §4.3, (4.10)–(4.11), printed p. 124) factors the adelic twisted orbital
integrals at a stable norm as a product over places of local orbital integrals, for Tamagawa
type measures on the centralizers. The product formula is the Library theorem
`splitTwistedOrbital_product`; the present module derives the version for an arbitrary Haar
measure on a commutative centralizer, normalized by the mass of a box, from the uniqueness of
Haar measure (Mathlib) and the scaling of compatible quotient measures. This lets a fixed
global centralizer measure be compared with products of local centralizer measures. The
mass-weighted orbital integral is a derived device of the Library: the product of the mass of
a fixed set and the orbital integral does not depend on the scale of the centralizer measure.
