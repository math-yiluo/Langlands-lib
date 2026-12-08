import Langlands.Representation.NormalizedIntertwining.Archimedean.RealMixedPairEntireNumerator

/-! Opposite mixed-size real crossing words on the induced modules. -/

noncomputable section

open scoped Topology

namespace Langlands.NormalizedIntertwining.Archimedean.RealMixedPair

open Filter Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open RealCharacterInducedSwap RealCharacterPair RealBlockMultiplier
open RealBlockFrobeniusMap RealBlockMultiplierAnalytic RealBlockJacquet RealKTypeCount
open RealInducedSwapGeneric (kFin_le_of_conditions pairParity_comm)
open RealInducedSwapInverse (generic_reverse_product reverse_generic)
open RealMixedPairGammaMap (inducedFirst_dataA inducedFirst_dataB characterFirst_dataA
  characterFirst_dataB inducedFirst_mem characterFirst_mem)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The standard module in the opposite order sits in the expanded target. -/
theorem opposite_le_expanded (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) :
    KF 3 (source (!b) c d) ≤ KF 3 (expandedTarget b c d) := by
  cases b
  · apply kFin_le_of_conditions (posChar_lQ c d)
    intro p e h
    rcases p with _ | _ | _ | p <;> cases h
  · apply kFin_le_of_conditions (posChar_lP c d)
    intro p e h
    rcases p with _ | _ | _ | p <;> cases h

/-- The entire crossing map with its codomain restricted to the opposite induced module. -/
def landedMap (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (z : ℂ) :
    KF 3 (source b c d) →ₗ[ℂ] KF 3 (source (!b) c d) :=
  LinearMap.codRestrict _ ((KF 3 (expandedTarget b c d)).subtype ∘ₗ entireMap b c d z) (by
    cases b
    · exact characterFirst_mem c d z
    · exact inducedFirst_mem c d z)

@[simp] theorem landedMap_val (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData)
    (z : ℂ) (f : KF 3 (source b c d)) :
    (landedMap b c d z f).val = (entireMap b c d z f).val := rfl

theorem landedMap_analytic (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData)
    (w : ℂ) (f : KF 3 (source b c d)) :
    IsWeaklyAnalyticAt (fun z => landedMap b c d z f) w := by
  let I := Submodule.inclusion (opposite_le_expanded b c d)
  obtain ⟨R, hR⟩ := I.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  have heq : (fun z => R (entireMap b c d z f)) = fun z => landedMap b c d z f := by
    funext z
    have hi : I (landedMap b c d z f) = entireMap b c d z f := Subtype.ext rfl
    rw [← hi]
    exact LinearMap.congr_fun hR _
  rw [← heq]
  exact (entireMap_analytic b c d w f).map R

theorem landedMap_mem_layer (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData)
    (z : ℂ) {N : ℕ} {f : KF 3 (source b c d)}
    (hf : f ∈ layer (realStandardModule 3 (source b c d)) (degreeLE 3 N)) :
    landedMap b c d z f ∈ layer (realStandardModule 3 (source (!b) c d)) (degreeLE 3 N) := by
  rw [mem_layer_iff, landedMap_val, ← mem_layer_iff]
  cases b
  · exact mem_layer_blockFrobMap (characterFirst_dataB c d z)
      (mem_layer_blockFrobMap (characterFirst_dataA c d z) hf)
  · exact mem_layer_blockFrobMap (inducedFirst_dataA c d z)
      (mem_layer_blockFrobMap (inducedFirst_dataB c d z) hf)

/-- Both character crossings of the order with the induced block first are generic. -/
def IsGenericMixedShift (c : RealCharacterData) (d : ComplexCharacterData) (z : ℂ) : Prop :=
  IsGenericParameter ((chA d).exponent - c.exponent + z) (pairParity c (chA d)) ∧
  IsGenericParameter ((chB d).exponent - c.exponent + z) (pairParity c (chB d))

theorem eventually_isGenericMixedShift (c : RealCharacterData) (d : ComplexCharacterData) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), IsGenericMixedShift c d z := by
  have hg (x : RealCharacterData) :=
    RealRegularizedCrossingSymbols.eventually_generic (x.exponent - c.exponent) (pairParity c x)
      (b := 1) one_ne_zero
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hg (chA d), hg (chB d)] with z hA hB hz
  have hne : z ≠ 0 := hz
  simpa only [IsGenericMixedShift, one_mul] using And.intro (hA hne) (hB hne)

private def shiftedFactor (x y : RealCharacterData) (z : ℂ) : ℂ :=
  gammaReal.denominator (realCharacterGammaArgument x y + (1 + z))

private theorem gamma_product {x y : RealCharacterData} {z : ℂ}
    (hg : IsGenericParameter (x.exponent - y.exponent + z) (pairParity y x))
    {j : ℤ} (hj : Even (j - pairParity y x)) :
    realGammaRegularizedMultiplier (y.exponent - x.exponent + -z) (pairParity x y) j *
      realGammaRegularizedMultiplier (x.exponent - y.exponent + z) (pairParity y x) j =
        shiftedFactor x y z * shiftedFactor y x (-z) := by
  have hj' : Even (j - pairParity x y) := pairParity_comm y x ▸ hj
  rw [realGammaRegularizedMultiplier_eq_of_generic hg hj,
    realGammaRegularizedMultiplier_eq_of_generic (reverse_generic hg) hj']
  have harg (u v : RealCharacterData) (w : ℂ) :
      gammaReal.denominator (u.exponent - v.exponent + w + (pairParity v u : ℂ) + 1) =
        shiftedFactor u v w := by
    unfold shiftedFactor realCharacterGammaArgument
    congr 1
    ring
  rw [harg, harg]
  rw [mul_mul_mul_comm, mul_comm (shiftedFactor y x (-z)), mul_assoc,
    generic_reverse_product hg, mul_one]

private theorem pairParity_B (c : RealCharacterData) (d : ComplexCharacterData) :
    pairParity c (chB d) = (c.parity.val : ℤ) := by
  rw [pairParity_comm, pairParity_chB_c, zero_add, Nat.mod_eq_of_lt c.parity.isLt]

private theorem opposite_blockFrobMap {n p : ℕ} {ds es ds' es' : List RealBlock}
    {ε ε' : ℤ} {σ σ' a : ℂ} {μ ν : ℤ → ℂ}
    (h : IsBlockFrobData n ds es p ε σ μ) (h' : IsBlockFrobData n es' ds' p ε' σ' ν)
    {f : KF n ds} {f' : KF n ds'} {g : KF n es'}
    (hf : f'.val = f.val) (hg : g.val = (blockFrobMap h f).val)
    (hprod : ∀ j : ℤ, Even (j - ε) → ν j * μ j = a) :
    blockFrobMap h' g = a • f' := by
  refine eq_of_blockFourierCoefficient_eq h.lt fun j k hk => ?_
  rw [blockFourierCoefficient_blockFrobMap h' _ hk]
  change ν j * blockFourierCoefficient n p j g.val k =
    blockFourierCoefficient n p j (a • f'.val) k
  rw [hg, blockFourierCoefficient_blockFrobMap h _ hk, blockFourierCoefficient_smul, hf,
    ← mul_assoc]
  by_cases hj : Even (j - ε)
  · rw [hprod j hj]
  · rw [blockFourierCoefficient_eq_zero_of_not_even h.lt h.par f hj k, mul_zero, mul_zero]

private theorem inducedFirst_product {c : RealCharacterData} {d : ComplexCharacterData} {z : ℂ}
    (hg : IsGenericMixedShift c d z) (f : KF 3 (lDC c d)) :
    landedMap false c d (-z) (landedMap true c d z f) =
      (reciprocalGamma true c d (1 + z) * reciprocalGamma false c d (1 + -z)) • f := by
  let G := landedMap true c d z f
  let H := blockFrobMap (inducedFirst_dataB c d z) f
  let J := Submodule.inclusion (opposite_le_expanded false c d) f
  have hA := opposite_blockFrobMap (inducedFirst_dataA c d z) (characterFirst_dataA c d (-z))
    (f := H) (f' := H) (g := G) rfl rfl (fun _ hj => gamma_product hg.1 hj)
  have hB := opposite_blockFrobMap (inducedFirst_dataB c d z) (characterFirst_dataB c d (-z))
    (f := f) (f' := J) (g := H) rfl rfl (fun _ hj =>
      gamma_product hg.2 (by rwa [pairParity_B]))
  apply Subtype.ext
  change (blockFrobMap (characterFirst_dataB c d (-z))
    (blockFrobMap (characterFirst_dataA c d (-z)) G)).val = _
  rw [hA, map_smul, hB, smul_smul]
  change (_ * _) • f.val = _ • f.val
  congr 1
  simp [reciprocalGamma, firstArgument, secondArgument, shiftedFactor, mul_assoc, mul_comm,
    mul_left_comm]

private theorem characterFirst_product {c : RealCharacterData} {d : ComplexCharacterData} {z : ℂ}
    (hg : IsGenericMixedShift c d z) (f : KF 3 (lCD c d)) :
    landedMap true c d z (landedMap false c d (-z) f) =
      (reciprocalGamma false c d (1 + -z) * reciprocalGamma true c d (1 + z)) • f := by
  let G := landedMap false c d (-z) f
  let H := blockFrobMap (characterFirst_dataA c d (-z)) f
  let J := Submodule.inclusion (opposite_le_expanded true c d) f
  have hB := opposite_blockFrobMap (characterFirst_dataB c d (-z)) (inducedFirst_dataB c d z)
    (f := H) (f' := H) (g := G) rfl rfl (fun j hj => by
      rw [mul_comm]
      exact gamma_product hg.2 (by rwa [pairParity_comm c (chB d)]))
  have hA := opposite_blockFrobMap (characterFirst_dataA c d (-z)) (inducedFirst_dataA c d z)
    (f := f) (f' := J) (g := H) rfl rfl (fun j hj => by
      rw [mul_comm]
      exact gamma_product hg.1 hj)
  apply Subtype.ext
  change (blockFrobMap (inducedFirst_dataA c d z)
    (blockFrobMap (inducedFirst_dataB c d z) G)).val = _
  rw [hB, map_smul, hA, smul_smul]
  change (_ * _) • f.val = _ • f.val
  congr 1
  simp [reciprocalGamma, firstArgument, secondArgument, shiftedFactor, mul_assoc, mul_comm,
    mul_left_comm]

/-- At generic shifts the opposite words compose to the product of their shifted Gamma factors. -/
theorem landedMap_opposite (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (z : ℂ)
    (hg : IsGenericMixedShift c d (if b then z else -z)) (f : KF 3 (source b c d)) :
    (landedMap (!b) c d (-z) (landedMap b c d z f)).val =
      (reciprocalGamma b c d (1 + z) * reciprocalGamma (!b) c d (1 + -z)) • f.val := by
  cases b
  · have h := characterFirst_product (z := -z) hg f
    rw [neg_neg] at h
    exact congrArg (fun v : KF 3 (lCD c d) => v.val) h
  · exact congrArg (fun v : KF 3 (lDC c d) => v.val) (inducedFirst_product hg f)

end Langlands.NormalizedIntertwining.Archimedean.RealMixedPair
