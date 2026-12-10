# Global stable matching on a regular twisted norm fibre over `ℚ`

The module `Langlands.Shimura.Unitary.HarrisClozelStableFibreMatching` fixes a regular unitary
unit `a` of the division algebra `A` and a point `y` of the adelic division group with
`y θ(y) = 1 ⊗ a`. Its main theorem, `divisionUnitaryStableOrbital_matching`, deduces a global
identity from local stable matching at the places of a finite set `T`. The identity compares the
sum of the global twisted orbital integrals over a finite family of fibre points with the sum of
the global unitary orbital integrals over a finite family of points of `G₀(𝔸_ℚ)`. Each point of
the first family has prescribed local representatives at `T` and the components of `y` outside
`T`; the second family is built in the same way from local unitary representatives. The proof
weights both sides by the mass of one box in the twisted centralizer of `y` and factors them over
the places of `T`.

## Setting

The notation is that of `HarrisClozelPlaceStableFibreMatching`; its page describes `D`, `G_ℚ`,
`G₀`, the twists `θ_v`, `divisionRationalLocalPoint D v a`, `ConjugacyRepresentatives`,
`placeFibreCentralizerEquiv`, `transportOrbitSubgroupMeasure`, `placeTwistedFibre D a v`,
`placeUnitaryStableSet D a v` and the predicate `IsPlaceStableFibreMatching`. In addition:

- `θ = divisionRationalAdelicTwist D` (module `HarrisClozelDivisionRationalPlaces`) is the adelic
  twist of `G_ℚ(𝔸_ℚ)`, with component `θ_v` at every place, and
  `divisionRationalAdelicPoint D a` is the adelic point `1 ⊗ a`. `jA` denotes the map
  `G₀(𝔸_ℚ) → G_ℚ(𝔸_ℚ)` induced by `unitaryDivisionInclusion D`.
- `divisionGoodLevels D i` and `unitaryGoodLevels D i` (modules `HarrisClozelDivisionGoodLevels`,
  `HarrisClozelUnitaryGoodLevels`) are the good compact open subgroups at the place `i`.
- `NE : AdelicHaarFactors ℚ G_ℚ (divisionGoodLevels D) S` and
  `NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) S` (module `AdelicHaarNormalization`) are
  local Haar measures `localMeasure v` giving the good levels volume one at the places outside
  the finite set `S`. `NE.scalar = c_E` and `NF.scalar = c_F` are the positive constants with
  ambient Haar measure equal to `c` times the product of the local measures at `T` and the tail
  measure outside `T`, for every finite `T ⊇ S` (`AdelicHaarFactors.ambient_eq_smul`).
- `adelicFibreCentralizerEquiv D ha hreg hy hx` (module `HarrisClozelAdelicFibreCentralizers`)
  applies when `y θ(y) = 1 ⊗ a` and `jA x = h⁻¹ (1 ⊗ a) h`. It is the isomorphism of topological
  groups, given by conjugation by `h`, from the twisted centralizer of `y` in `G_ℚ(𝔸_ℚ)` to the
  centralizer of `x` in `G₀(𝔸_ℚ)`.
- `finiteSetDecompositionFin K G T d` (module `AdelicOrbitalSplit`), for an enumeration
  `d : Fin m ≃ T`, splits `G(𝔸_K)` as the product of the groups `G(K_{d k})` with the subgroup
  `awayKernel K G T` of points with trivial components at `T`. `awayUnitSubgroup U` is the
  subgroup of that kernel with components in `U i` at all `i ∉ T`.
- `splitCentralizerValueBox`, `measure_splitCentralizerValueBox_toReal_ne_zero` and
  `massWeightedTwistedOrbitalIntegral_splitValueBox` come from the module
  `SplitOrbitalBoxProduct`. A value box of the twisted centralizer of `δ` consists of the elements
  whose components at `T` lie in given sets `B k` and whose away part lies in a given set.
- `IsAdelicFactorization ℚ T φT U φ` (module `GeneralLinearBaseChangeLocal`) says that
  `φ(x) = Π_{i ∈ T} φT i (x_i)` if `x_i ∈ U i` for every `i ∉ T`, and `φ(x) = 0` otherwise: `φ` is
  the restricted tensor product of the `φT i` at `i ∈ T` and of the indicators of the `U i`
  outside `T`.
- `IsCompatible H μG μH ν` (module `Langlands.Analysis.Local.QuotientMeasure`) says that the
  measure `ν` on `G / H` is the quotient of `μG` by `μH`.

## Definitions

- `divisionCentralizerBox D T y Kc` is the set of elements `c` of the twisted centralizer of `y`
  in `G_ℚ(𝔸_ℚ)` such that `c_v ∈ Kc v` for every `v ∈ T` and `c_i ∈ divisionGoodLevels D i` for
  every `i ∉ T`. Here `Kc v` is a set in the twisted centralizer of `y_v` in `G_ℚ(ℚ_v)`, and the
  condition at `v` is written as `c_v ∈ Subtype.val '' Kc v`.
- The local instance `instIsMulRightInvariantTransportOrbitSubgroupMeasure'` records that
  `transportOrbitSubgroupMeasure h m` is right invariant when `m` is. It restates the Library
  theorem `transportOrbitSubgroupMeasure_isMulRightInvariant` (module
  `HarrisClozelFibreConjugation`) as an instance, so that compatibility conditions with
  transported measures can be stated.

## Results

### Measures carried along equal subgroups

These hold for any subgroups `H' = H` of a topological group `G` (equality `h`) and a measure
`m0` on `H`. The first two are stated for a measure `m'` with `hm : m' = transportOrbitSubgroupMeasure h m0`,
so that a proof can replace the transport by a variable.

- `eq_transportOrbitSubgroupMeasure_preimage_val h m0 m' hm s`: for every set `s ⊆ G`,
  `m' (Subtype.val ⁻¹' s) = m0 (Subtype.val ⁻¹' s)`.
- `eq_transportOrbitSubgroupMeasure_setOf h m0 m' hm P s' s hs' hs`: if
  `s' = {c ∈ H' | P c}` and `s = {c ∈ H | P c}` for one condition `P` on `G`, then `m' s' = m0 s`.
- `isCompatible_congr_measure h hc`: if `μH = μH'` and `ν` is compatible with `μG` and `μH`, then
  `ν` is compatible with `μG` and `μH'`.

### Boxes in a split adelic group

Here `K` is a number field, `G` an affine group scheme over `K`, `T` a finite set of places,
`d : Fin m ≃ T`, `Θ` an endomorphism of `G(𝔸_K)` and `δ ∈ G(𝔸_K)`.

- `finiteSetDecompositionFin_symm_eq_of_atPlace d x p hT hout`: if `x_{d k}` is the `k`-th
  component of `p.1` for every `k` and `x_i = (p.2)_i` for every `i ∉ T`, then the splitting sends
  `x` to `p`.
- `measurableSet_splitCentralizerValueBox d Θ δ B hB U`: the value box with measurable sets `B k`
  and an open subgroup `U` of the away kernel is measurable (for `G` locally of finite type).
- `mem_splitCentralizerValueBox_iff_atPlace d Θ δ B U c`: with away part `awayUnitSubgroup U`,
  `c` lies in the value box exactly when `c_{d k} ∈ B k` for every `k` and `c_i ∈ U i` for every
  `i ∉ T`.
- `splitCentralizerValueBox_eq_setOf_atPlace d Θ δ B U`: for sets `B v` indexed by `v ∈ T`, the
  value box with sets `B (d k)` and away part `awayUnitSubgroup U` equals
  `{c | (∀ v ∈ T, c_v ∈ B v) ∧ ∀ i ∉ T, c_i ∈ U i}`.

### The global fibre

Let `a ∈ D.involution.unitary` be regular (`ha`, `hreg`).

- `mem_twistedCentralizer_divisionRationalAdelicTwist_iff_atPlace`: `c` lies in the twisted
  centralizer of `y` in `G_ℚ(𝔸_ℚ)` exactly when `c_v` lies in the twisted centralizer of `y_v` in
  `G_ℚ(ℚ_v)` for every place `v`.
- `twistedCentralizer_divisionRationalAdelicTwist_eq D ha hreg hy hy₀`: all points `y` of
  `G_ℚ(𝔸_ℚ)` with `y θ(y) = 1 ⊗ a` have the same twisted centralizer.
- `mul_divisionRationalAdelicTwist_of_atPlace`: if `y_v ∈ placeTwistedFibre D a v` for every
  place `v`, then `y θ(y) = 1 ⊗ a`.
- `map_eq_conj_of_atPlace`: if the image of `y'_v` is `g_v⁻¹ (1 ⊗ a) g_v` at every place `v`, then
  `jA y' = g⁻¹ (1 ⊗ a) g`.
- `placeFibreCentralizerEquiv_val_congr`: the value of `placeFibreCentralizerEquiv D ha hreg v hy h`
  at `c` depends only on the conjugator `g` in `h`, not on the point of `G₀(ℚ_v)`.

### Global matching

- `sum_univ_fintype_congr i₁ f`: a sum over `Finset.univ` does not depend on the `Fintype`
  instance.
- `measure_divisionCentralizerBox_toReal_ne_zero D NE ha hreg hy hST htail mC Kc hKc hKn M`:
  assume that Haar measure on `G_ℚ(𝔸_ℚ)` is right invariant, `y θ(y) = 1 ⊗ a`, `S ⊆ T`, and for
  every `i ∉ T` the component `y_i` lies in `divisionGoodLevels D i` and satisfies the twisted
  coset condition `IsTwistedCosetCondition θ_i y_i (divisionGoodLevels D i)`. Let `mC v` be Haar
  measures on the local twisted centralizers of `y_v` and `Kc v` compact neighbourhoods of `1`
  there. Then every right-invariant Haar measure `M` on the twisted centralizer of `y` satisfies
  `(M (divisionCentralizerBox D T y Kc)).toReal ≠ 0`.
- `divisionCentralizerBox_mul_twistedOrbitalIntegral D NE ha hreg hy hST htail mC Kc hKc hx hxout r hxT νD hνD M ν hν φT φ hφ`:
  with the hypotheses on `y`, `T`, `mC`, `Kc` above, the `mC v` also right invariant, let
  `x θ(x) = 1 ⊗ a`, `x_i = y_i` for `i ∉ T` and `x_v = r v` for `v ∈ T`. Let `νD v` be compatible
  with `NE.localMeasure v` and `mC v` carried to the twisted centralizer of `r v`, `M` a
  right-invariant Haar measure on the twisted centralizer of `y`, and `ν` compatible with Haar
  measure and `M` carried to the twisted centralizer of `x`. If
  `IsAdelicFactorization ℚ T φT (divisionGoodLevels D) φ`, then

  `M(box).toReal · TO_θ(x, ν, φ) = c_E · Π_{v ∈ T} (mC v (Kc v)).toReal · Π_{v ∈ T} TO_{θ_v}(r v, νD v, φT v)`.
- `divisionCentralizerBox_mul_unitaryOrbitalIntegral D NF ha hreg hy hST mC Kc hKc hx htail r g hr hxT hhT νU hνU M ν hν fT f hf`:
  assume that Haar measure on `G₀(𝔸_ℚ)` is right invariant, `y θ(y) = 1 ⊗ a`, `S ⊆ T`, and the
  `mC v` are right-invariant Haar measures (no good-level condition on `y` is needed). Let
  `x ∈ G₀(𝔸_ℚ)` with `jA x = h⁻¹ (1 ⊗ a) h`, where for every `i ∉ T` the components `x_i` and
  `h_i` lie in the good levels and `x_i` satisfies the coset condition
  `IsTwistedCosetCondition id x_i (unitaryGoodLevels D i)`, and `x_v = r v`, `h_v = g v` for
  `v ∈ T` with image of `r v` equal to `(g v)⁻¹ (1 ⊗ a) (g v)`. Let `νU v` be compatible with
  `NF.localMeasure v` and the image of `mC v` under `placeFibreCentralizerEquiv` at
  `(r v, g v)`, `M` a right-invariant Haar measure on the twisted centralizer of `y`, and `ν`
  compatible with Haar measure and the image of `M` under `adelicFibreCentralizerEquiv` at `x`.
  If `IsAdelicFactorization ℚ T fT (unitaryGoodLevels D) f`, then

  `M(box).toReal · O(x, ν, f) = c_F · Π_{v ∈ T} (mC v (Kc v)).toReal · Π_{v ∈ T} O(r v, νU v, fT v)`.
- `divisionUnitaryStableOrbital_matching`: assume that Haar measures on `G_ℚ(𝔸_ℚ)` and `G₀(𝔸_ℚ)`
  are right invariant, `y θ(y) = 1 ⊗ a`, `y' ∈ G₀(𝔸_ℚ)`, `g ∈ G_ℚ(𝔸_ℚ)`, `S ⊆ T`, and for every
  `i ∉ T`: `y_i`, `y'_i` and `g_i` lie in the good levels and `y_i`, `y'_i` satisfy the coset
  conditions above. At each `v ∈ T` let `rD v` be representatives of the twisted classes of
  `placeTwistedFibre D a v` and `rU v` representatives of the conjugacy classes of
  `placeUnitaryStableSet D a v`, with `gU v l` such that the image of `rU v l` is
  `(gU v l)⁻¹ (1 ⊗ a) (gU v l)`. Assume
  `IsPlaceStableFibreMatching D ha hreg v hy_v (rD v) (rU v) (gU v) (hgU v) (NE.localMeasure v) (NF.localMeasure v) (φT v) (fT v)`
  for every `v ∈ T`, where `hy_v` says that `y_v` lies on the local fibre. Let `φ` and `f` be
  restricted tensor products over `T` of `φT` and `fT`.

  For every choice `t` of an index of `rD v` at each `v ∈ T`, let `Y t` be a point with
  `Y t θ(Y t) = 1 ⊗ a`, with components `rD v (t v)` at `v ∈ T` and `y_i` at `i ∉ T`. For every
  choice `t'` of an index of `rU v` at each `v ∈ T`, let `Y' t'` and `gY t'` have components
  `rU v (t' v)`, `gU v (t' v)` at `v ∈ T` and `y'_i`, `g_i` at `i ∉ T`, with
  `jA (Y' t') = (gY t')⁻¹ (1 ⊗ a) (gY t')`. Let `M` be a right-invariant Haar measure on the
  twisted centralizer of `y`, `ν t` compatible with Haar measure and `M` carried to the twisted
  centralizer of `Y t`, and `ν' t'` compatible with Haar measure and the image of `M` under
  `adelicFibreCentralizerEquiv` at `Y' t'`. Then

  `c_F · Σ_t TO_θ(Y t, ν t, φ) = c_E · Σ_{t'} O(Y' t', ν' t', f)`.

## Proofs

The box lemmas split the adelic groups at `T` with the enumeration `d = T.equivFin.symm` and
apply the results of `SplitOrbitalBoxProduct`.

- `measure_divisionCentralizerBox_toReal_ne_zero`: by `splitCentralizerValueBox_eq_setOf_atPlace`
  the box is the value box with sets `Subtype.val '' Kc v` and away part the away unit subgroup of
  the good levels. The away unit subgroup is compact (`isCompact_awayUnitSubgroup`, from
  `NE.uniformlyIntegral` and compactness of the good levels outside `S`), contains the away part
  of `y`, is stable under the twist, and the twisted coset condition holds there
  (`isTwistedCosetCondition_awayUnit`). The twisted centralizer of `y` is commutative
  (`centralizerAtPlace_mul_comm` with `localTwistedCentralizer_mul_comm`), so Haar measures on
  it and on its away part are right invariant (`isMulRightInvariant_of_forall_mul_comm`).
  Compatible quotient measures exist (`compatibleMeasureExists`). The local masses `mC v (Kc v)`
  are positive (`Kc v` is a neighbourhood of `1`) and finite (`Kc v` is compact).
  `measure_splitCentralizerValueBox_toReal_ne_zero` then gives the result.
- `divisionCentralizerBox_mul_twistedOrbitalIntegral`: `finiteSetDecompositionFin_symm_eq_of_atPlace`
  splits `x` as `((r v)_v, away part of y)`. The theorem
  `massWeightedTwistedOrbitalIntegral_splitValueBox` is applied at `x` with the local measures
  `mC v` carried to the twisted centralizers of `r v` (equal to those of `y_v`), the measure `M`
  carried to the twisted centralizer of `x` (equal to that of `y` by
  `twistedCentralizer_divisionRationalAdelicTwist_eq`), ambient Haar measure equal to `c_E` times
  the product measure (`NE.ambient_eq_smul`), and the split product function equal to `φ`
  (`splitProductFunction_eq_of_factorization`). The tail measure of the away unit subgroup is one
  (`NE.tailMeasure_unit`). The value boxes at `x` and at `y` are cut out by one condition on the
  underlying adelic points, so `eq_transportOrbitSubgroupMeasure_setOf` identifies the carried
  mass with `M (divisionCentralizerBox D T y Kc)`; `eq_transportOrbitSubgroupMeasure_preimage_val`
  identifies the local masses with `mC v (Kc v)`. The carried measures are first replaced by
  variables equal to them, with their instances and compatibility conditions moved along that
  equality by `isCompatible_congr_measure`. Products over `Fin T.card` are reindexed over `T` by
  `Equiv.prod_comp`.
- `divisionCentralizerBox_mul_unitaryOrbitalIntegral`: the same with the identity twist on
  `G₀(𝔸_ℚ)`. The local measures are the images of `mC v` under `placeFibreCentralizerEquiv` and
  the global measure is the image of `M` under `adelicFibreCentralizerEquiv`; these are right
  invariant because the centralizers are commutative (`localUnitaryCentralizer_mul_comm`). The
  preimage of the unitary value box at `x` under the adelic correspondence is
  `divisionCentralizerBox D T y Kc`. At `v ∈ T` this uses `atPlace_adelicFibreCentralizerEquiv`,
  `placeFibreCentralizerEquiv_val_congr` (to replace the conjugator `h_v` by `g v`) and
  injectivity of the correspondence. Outside `T` it uses
  `placeFibreCentralizerEquiv_mem_unitaryGoodLevels_iff`, since `h_i` lies in the good level.
- `divisionUnitaryStableOrbital_matching`: choose Haar measures `mC v` on the local twisted
  centralizers of `y_v`, which are right invariant by commutativity, and compact neighbourhoods
  `Kc v` of `1`. Choose local quotient measures `νD v j` and `νU v l` compatible with
  `NE.localMeasure v`, `NF.localMeasure v` and `mC v` carried, respectively mapped, to the
  centralizers of the representatives. The local hypothesis gives
  `Σ_j TO_{θ_v}(rD v j) = Σ_l O(rU v l)` at every `v ∈ T`. For each `t` and `t'` the two box
  lemmas express `M(box)` times the global integrals as `c_E` (respectively `c_F`) times
  `Π_v mC v (Kc v)` times a product of local integrals. Summing over `t` and `t'`,
  `Fintype.prod_sum` turns the sums of products into products of the local sums. Both sides of
  the claim, multiplied by `M(box)`, become `c_E c_F Π_v mC v (Kc v)` times equal products. The
  factor `M(box)` is cancelled since it is nonzero (`measure_divisionCentralizerBox_toReal_ne_zero`).
  `sum_univ_fintype_congr` matches the `Fintype` instance of the index types in the statement
  with the one used in the proof.

## Scope

- The families `Y`, `Y'`, `gY` are hypotheses, as are the fibre and conjugation equations they
  satisfy. The module does not construct global points with prescribed components, and it does
  not identify the index set of `t` with a set of global twisted classes in the fibre, nor the
  index set of `t'` with a set of global conjugacy classes. That identification uses
  uniqueness of the good-place classes, which this module does not prove.
- Local stable matching at the places of `T` is a hypothesis (`IsPlaceStableFibreMatching`). The
  module proves no instance of it.
- The good-place conditions outside `T` (good levels and coset conditions) are hypotheses on
  `y`, `y'` and `g`. Outside `T` the functions `φ` and `f` are the indicators of the good levels,
  which have volume one; no fundamental lemma is used.
- The identity carries the constants `c_E` and `c_F` of `NE` and `NF`; it does not compare them.
- Only norms `1 ⊗ a` of rational regular unitary units `a` are treated, and only the regular
  case. No signs or endoscopic terms occur.

## Origin

Clozel (1991, §4.3, (4.14), printed p. 125) defines the global stable twisted orbital integral
at a regular elliptic `γ` of the unitary group as the sum of the twisted orbital integrals of
`φ` over the points `η` of the adelic group with norm `γ`, modulo twisted conjugacy. He notes
that the norm condition is an equality of local stable classes at every place. In §4.4 (printed
pp. 125–126) local functions are called associated by (4.15). Lemma 4.6 deduces the trace
identity `trace(R(φ) I_θ) = ½ trace r(f)` from (4.2), (4.4), (4.6) and (4.13) when the local
components are associated at every place. The deduction, which Clozel leaves implicit, uses
that for factorizable `φ` and `f` the global stable orbital integrals are products of local
stable ones, which agree by association at every place.

`divisionUnitaryStableOrbital_matching` is a form of this step on the fibre of one norm `1 ⊗ a`.
The sum over the families `t` of local twisted representatives at `T` is a sum of products of
local twisted orbital integrals, hence the product over `T` of the local stable twisted sums;
outside `T` the components are fixed. The unitary side is treated in the same way. Global and
local measures are related through one Haar measure `M` on the twisted centralizer of `y`, its
images under the centralizer correspondences, and the mass of the box
`divisionCentralizerBox D T y Kc`, which cancels. Clozel instead fixes Tamagawa measures. The box
method and the splitting of the adelic groups come from the Library modules
`SplitOrbitalBoxProduct` and `AdelicOrbitalSplit`. The remaining results are elementary facts
about the adelic fibre and its centralizers, proved from Library results.
