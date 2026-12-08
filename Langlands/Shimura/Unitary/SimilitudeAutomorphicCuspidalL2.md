# Harris automorphic forms with trivial positive real character as classical cusp forms

Lean module: `Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalL2`.

Let `D : CentralSimpleUnitaryData E K A n` be central simple unitary data with Harris signature
charts `C`, `GG = D.rationalGroupScheme` the similitude group scheme over `ℚ`, and
`D.automorphicForms C` the automorphic forms on `GG(ℝ) × GG(𝔸_f)` (`D.AdelicPoints`). These are
smooth, left `GG(ℚ)`-invariant, fixed by a compact open subgroup of `GG(𝔸_f)`, `K_∞`-finite and
`𝔷`-finite, where `K_∞ = D.archimedeanCentralizer C`. Write `𝒜_1` for the forms of trivial
positive real character, `D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1`:
the forms invariant under right translation of the real variable by the positive real scalars.

For a division algebra `A`, this module identifies `𝒜_1` with the square-integrable cusp forms
on the canonical quotient `[GG] = A_G GG(ℚ) \ GG(𝔸)` of the group scheme. These are the
continuous functions on `[GG]` represented by elements of
`GroupSchemeFunctions.AdelicCuspidalForms` (Mœglin–Waldspurger, *Spectral decomposition and
Eisenstein series*, I.2.17–I.2.18). The archimedean level is any maximal compact subgroup
`Kinf` of the infinite adelic points between the infinite adelic image of `K_c` and the maximal
compact subgroup `D.infiniteRealMaximalCompact C` of the module
`Langlands.Shimura.Unitary.SimilitudeGroupSchemeAutomorphicMaximalCompact`; for instance
`Kinf = D.infiniteRealMaximalCompact C`, or the archimedean factor of a maximal compact subgroup
of `GG(𝔸)` given by `exists_maximalCompact_infiniteRealMaximalCompact`. The identification
holds for every signature, including `GU(1,1)` over `ℚ`. The resulting injective map
`Φ : 𝒜_1 → L²([GG])` has range exactly `canonicalCuspidalFormL2Image`, and it intertwines the
finite adelic actions and the action of `K_∞`.

Three facts carry the comparison:

* the split centre `A_G` consists of the positive real scalars;
* `[GG]` is compact (`compactCanonicalRationalQuotients`), so the functions are bounded, which
  gives moderate growth with exponent `0`;
* `GG` has no proper rational parabolic subgroup (`isEmpty_properRationalParabolic`), so the
  cusp condition is vacuous.

## Results (namespace `Langlands.Shimura.CentralSimpleUnitaryData`)

### The split centre consists of positive real scalars

* `exists_realScalar_of_mem_canonicalSubgroup`: for a division datum, every `z` in the canonical
  split-centre subgroup `canonicalSubgroup ℚ GG` (the group `A_G`) satisfies
  `D.adelicPointsContinuousEquiv z = (D.realScalar t, 1)` for some `t > 0`. The canonical
  subgroup is the positive image of the scalar torus (`imageSubgroup_eq_canonicalSubgroup` for
  `SchemeModel.scalarTorus_isSplitComponent`). An element of that image is the scalar similitude
  of a positive real idele `t`, which has infinite component `t` and finite component `1`. The
  converse inclusion is `adelicPointsContinuousEquiv_symm_realScalar_mem_canonicalSubgroup`
  (module `Langlands.Shimura.Unitary.SimilitudeScalarSplitCentre`).

### Continuity of automorphic forms

* `continuous_of_mem_automorphicForms`: every automorphic form is continuous on
  `GG(ℝ) × GG(𝔸_f)`. Each archimedean slice is smooth, hence continuous. A compact open subgroup
  `L` fixes the form, so near a point `p` the form agrees with its slice at `p.2`.

### Finiteness under a subgroup of finite index

* `IsInfiniteSubgroupFiniteFunction.of_cosets`: suppose every element `x` of `Kinf'` has
  `r j · x ∈ Kinf` for one of finitely many `r j`. Then a function finite under right
  translation by `Kinf` is finite under `Kinf'`. The span of the `Kinf'`-translates lies in the
  sum of the images of the `Kinf`-span under right translation by the `(r j)⁻¹`.

### The function on the group scheme of an automorphic form

For an automorphic form `f`, set `φ = f ∘ D.adelicPointsContinuousEquiv`, a function on the
adelic points `GG(𝔸)` of the group scheme.

* `isLeftInvariantUnder_canonicalRationalSubgroup`: for a division datum, if `f` is invariant
  under the positive real scalars, then `φ` is left invariant under
  `canonicalRationalSubgroup ℚ GG = A_G GG(ℚ)`. Elements of `A_G` act as central real scalars,
  and `GG(ℚ)` acts by the left invariance of `f`.
* `isAdelicSmoothFunction_comp`: `φ` is smooth (`IsAdelicSmoothFunction`). It is continuous, its
  infinite slices are the slices of `f` (`isPlotSmooth_slice`), and the preimage of a compact
  open subgroup fixing `f` fixes `φ`.
* `isInfiniteSubgroupFiniteFunction_infiniteArchimedeanCompact`: `φ` is finite under the
  infinite adelic image of `K_c`, the image of the finite-dimensional `K_∞`-orbit span of `f`.
* `isInfiniteSubgroupFiniteFunction_of_le_infiniteRealMaximalCompact`: `φ` is finite under every
  subgroup of `D.infiniteRealMaximalCompact C`. The proof applies `of_cosets` with the finitely
  many coset representatives of `K_c` in `KottwitzReal.harrisRealMaximalCompact D C`
  (`exists_harrisRealMaximalCompact_cosetRepresentatives`).
* `isCenterFiniteFunction_comp`: `φ` is `𝔷`-finite, by `isCenterFinite_iff_adelicSlice`.

### The function on the canonical quotient

* `canonicalQuotientFunction`: for a division datum and `f` invariant under the positive real
  scalars, `φ` descends to a continuous function on `CanonicalQuotient ℚ GG`
  (`LeftCosetSpace.lift`), with value `f (D.adelicPointsContinuousEquiv g)` at the coset of `g`
  (`canonicalQuotientFunction_mk`).
* `isAutomorphicFunctionOn_comp`: for every subgroup `Kinf ≤ D.infiniteRealMaximalCompact C`
  and every matrix representation `rho`, `φ` is an automorphic function
  (`IsAutomorphicFunctionOn`) for the principal rational subgroup, `Kinf` and `rho`. Moderate
  growth holds with constant `‖q‖ + 1` and exponent `0`, where `q` is the descended function on
  the compact quotient (`compactCanonicalRationalQuotients`).

### Forms of trivial positive real character as square-integrable cusp forms

Fix the smooth structure `hsmooth`, the commutator data `hcalc`, a closed matrix representation
`rho` of positive rank, `hPD : ParabolicDynamicStatement` and the connected reductive structure
`hG`. Let `Kinf` be a maximal compact subgroup (`hK`) of the infinite adelic points with
`D.infiniteArchimedeanCompact C ≤ Kinf` (`hle₁`) and `Kinf ≤ D.infiniteRealMaximalCompact C`
(`hle₂`). Let `μ₀ = canonicalMeasure ℚ GG` with its right
invariance `canonicalMeasure_rightInvariant ℚ GG centralSplitTorusCharacter hG`.

* `adelicCuspidalForm`: `φ` as an element of `AdelicCuspidalForms ℚ GG Kinf rho …`, by
  `ofRationalSmoothFunction` and `isAutomorphicFunctionOn_evaluate_iff`. The vanishing of the
  constant terms is vacuous by `isEmpty_properRationalParabolic`.
* `canonicalQuotientFunction_mem_cuspidalFormL2`: the descended function lies in
  `quotientCuspidalFormL2Subrepresentation`. It is represented by `adelicCuspidalForm`. It is
  square integrable because a continuous function on the compact quotient has an `L²` class
  (`canonicalContinuousToL2`).
* `automorphicCharacterForms_one_realScalar`: forms in `𝒜_1` are invariant under the positive
  real scalars (`automorphicPositiveRealScalar_apply` with trivial character).
* `cuspidalFormL2Functions`: the linear map `𝒜_1 → QuotientCuspidalFormL2Functions …`. Its value
  at the coset of `g` is `φ (D.adelicPointsContinuousEquiv g)` (`cuspidalFormL2Functions_apply`).
  * `cuspidalFormL2Functions_injective`: the map is injective, since
    `D.adelicPointsContinuousEquiv` is bijective.
  * `cuspidalFormL2Functions_surjective`: the map is surjective. A square-integrable cusp form
    pulls back to `GG(𝔸)`. The pullback is left invariant under `A_G GG(ℚ)`, and it is smooth,
    `Kinf`-finite and `𝔷`-finite. Its transport is an automorphic form by
    `adelicFunctionEquiv_mem_automorphicForms_of_le`, applied with `hle₁`. The transport is
    invariant under the positive real scalars, which lie in `A_G`, so it lies in `𝒜_1`.
* `cuspidalFormL2Equiv`: the resulting linear isomorphism
  `𝒜_1 ≃ QuotientCuspidalFormL2Functions …`.
* `cuspidalFormL2Functions_finiteAction`: the map intertwines the finite adelic action
  `automorphicCharacterFiniteAction` at `g` with `quotientCuspidalFormL2FiniteRightAction` at
  `D.finiteAdelicPointsContinuousEquiv.symm g`.
* `cuspidalFormL2Functions_kAction`: the map intertwines `automorphicCharacterKAction` at
  `k ∈ K_∞` with right translation on the quotient by
  `ofInfinite (D.infiniteAdelicPointsContinuousEquiv.symm k)`.
* `cuspidalL2Map`: the map `Φ : 𝒜_1 → L²([GG], μ₀)`, the composite with
  `quotientCuspidalFormL2ToLp`.
  * `cuspidalL2Map_injective`: `Φ` is injective, by `canonicalCuspidalFormL2ToLp_injective`.
  * `coeFn_cuspidalL2Map`: `Φ φ` is almost everywhere the continuous function.
  * `mem_range_cuspidalL2Map_iff`: the range of `Φ` is
    `canonicalCuspidalFormL2Image ℚ GG centralSplitTorusCharacter Kinf rho …`.
  * `cuspidalL2Map_finiteAction`: `Φ` intertwines `automorphicCharacterFiniteAction` with
    `rationalQuotientL2FiniteRightAction`.
  * `cuspidalL2Map_eq_canonicalContinuousToL2`: on the compact quotient, `Φ φ` is
    `canonicalContinuousToL2` of the continuous function.
  * `cuspidalL2Map_kAction`: `Φ` intertwines `automorphicCharacterKAction` at `k` with
    `canonicalL2RightAction` at `ofInfinite (D.infiniteAdelicPointsContinuousEquiv.symm k)`, by
    `canonicalContinuousToL2_rightTranslate`.
