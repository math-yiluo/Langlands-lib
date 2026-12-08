# Group-scheme automorphic functions on `GG` for a maximal compact containing `K_c`

Lean module: `Langlands.Shimura.Unitary.SimilitudeGroupSchemeAutomorphicMaximalCompact`.

Let `D : CentralSimpleUnitaryData E K A n` be central simple unitary data with Harris signature
charts `C`, `GG = D.rationalGroupScheme` the similitude group scheme over `ℚ`, `K_∞ =
D.archimedeanCentralizer C` Kottwitz's centralizer of the Hodge point in `GG(ℝ)`, and `K_c =
D.archimedeanCompact C = K_∞ ∩ ker ν` its compact part (multiplier one). The module
`Langlands.Shimura.Unitary.SimilitudeGroupSchemeAutomorphic` compares functions on the adelic
points `GG(𝔸)` of the group scheme with automorphic forms on `GG(ℝ) × GG(𝔸_f)`
(`adelicFunctionEquiv_mem_automorphicForms`). Its proof uses Harris's rank alternative only to
know that every element of `K_∞` has positive multiplier, and it measures finiteness under the
infinite adelic image of `K_c`. This module gives the same comparison for every signature
(including `GU(1,1)` over `ℚ`, where `K_c` need not be maximal compact in `GG(ℝ)`), with
finiteness measured under any subgroup of the infinite adelic points containing `K_c`, in
particular a maximal compact one.

## Results (namespace `Langlands.Shimura.CentralSimpleUnitaryData`)

### A maximal compact subgroup containing `K_c`

* `infiniteRealMaximalCompact C`: the maximal compact subgroup
  `KottwitzReal.harrisRealMaximalCompact D C` of `GG(ℝ)` (module
  `Langlands.Shimura.PEL.HarrisRealMaximalCompact`), pulled back along the topological group
  isomorphism `D.infiniteAdelicPointsContinuousEquiv : GG(𝔸_{ℚ,∞}) ≃ GG(ℝ)`.
* `infiniteRealMaximalCompact_isMaximalCompact`: it is a maximal compact subgroup
  (`CompactIwasawa.IsMaximalCompact`), by `CompactIwasawa.isMaximalCompact_comap_equiv`.
* `archimedeanCompact_le_harrisRealMaximalCompact`: `K_c ≤ harrisRealMaximalCompact D C`, from
  `KottwitzReal.archimedeanCentralizer_inf_ker_le_harrisRealMaximalCompact`; and
  `infiniteArchimedeanCompact_le_infiniteRealMaximalCompact`, the same inclusion on the infinite
  adelic points.
* `exists_maximalCompact_infiniteRealMaximalCompact`: some maximal compact subgroup `Kmax` of
  `GG(𝔸)` (`AdelicGroupPoints.IsMaximalCompactSubgroup`) has archimedean factor
  `Kmax.comap ofInfinite = infiniteRealMaximalCompact C`. The proof takes the finite factor of a
  maximal compact subgroup of `GG(𝔸)` supplied by the parabolic Iwasawa decomposition
  (`AdelicGroupPoints.parabolicIwasawaStatement`, for the parabolic `GG` itself and the connected
  reductive structure `D.rationalGroupScheme_isConnectedReductive C`), and forms the product
  subgroup `AdelicGroupPoints.factorSubgroup` with `infiniteRealMaximalCompact C`; it is maximal
  compact by `AdelicGroupPoints.isMaximalCompactSubgroup_factorSubgroup_iff`, and its
  archimedean factor is computed by `AdelicGroupPoints.comap_ofInfinite_factorSubgroup`.

### Automorphic functions without the rank alternative

* `exists_archimedeanCompact_mul_positiveRealScalar`: every `k ∈ K_∞` is `k₀ · t` with
  `k₀ ∈ K_c` and `t > 0` a real scalar (`D.realScalar t`). The multiplier `m = ν(k)` is positive
  by `KottwitzReal.multiplier_pos_of_mem_archimedeanCentralizer` (valid for every signature);
  take `t = √m` and `k₀ = k · (√m)⁻¹`, whose multiplier is `m · (√m)⁻² = 1`.
* `IsInfiniteSubgroupFiniteFunction.mono`: finiteness of a function under right translation by a
  subgroup of the infinite adelic points passes to smaller subgroups, since the spanning set of
  translates shrinks.
* `isFiniteVector_archimedeanTranslation_of_le`: for a division datum, a function `φ` on
  `GG(𝔸)` that is left invariant under `canonicalRationalSubgroup` (the group `A_G GG(ℚ)`),
  finite under a subgroup `Kinf` containing the infinite adelic image of `K_c`, and whose
  transport `D.adelicFunctionEquiv φ` is smooth, transports to a `K_∞`-finite vector of
  `D.archimedeanTranslation C`. By `mono`, `φ` is finite under `K_c`; for `k = k₀ · t ∈ K_∞`,
  right translation by `k` agrees with right translation by `k₀` on the transport of such `φ`
  (`realTranslation_eq_of_archimedeanCentralizer`, as positive real scalars lie in `A_G`), so the
  `K_∞`-orbit span lies in the transport of the finite-dimensional `K_c`-span.
* `adelicFunctionEquiv_mem_automorphicForms_of_le`: for a division datum, a smooth structure
  `hsmooth` with adelic commutator data `hcalc`, and a subgroup `Kinf ⊇ K_c` of the infinite
  adelic points, a function on `GG(𝔸)` that is left invariant under `A_G GG(ℚ)`, adelic smooth,
  `Kinf`-finite and center-finite (`IsCenterFiniteFunction`) transports to an element of
  `D.automorphicForms C`. The four conditions of `mem_automorphicForms_iff` are checked as in
  `adelicFunctionEquiv_mem_automorphicForms`: left `GG(ℚ)`-invariance from the rational part of
  `canonicalRationalSubgroup`; right invariance under an open compact subgroup of `GG(𝔸_f)` by
  van Dantzig's theorem applied to the open subgroup fixing `φ`; `K_∞`-finiteness by the
  previous result; and `Z(𝔤_ℂ)`-finiteness through `isCenterFinite_iff_adelicSlice`.
