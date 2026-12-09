import Langlands.BaseChange.CyclicIwahoriSimpleCosets
import Langlands.Covering.KazhdanPatterson.KPIwahoriWeylCoordinates
import Langlands.Covering.KazhdanPatterson.KPSimpleLaurent

/-! # The simple intertwiner on genuine upper-Iwahori fixed vectors -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open MeasureTheory ValuativeRel
open scoped NNReal ENNReal

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation permutation_inv simpleReflection)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear.PositiveSpherical (ne_of_succ lt_of_succ residueUnit simpleRootUnique
  residueAbsoluteNNReal_zpow_inv isUniformizingElement_of_ord_eq_one)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open BushnellKutzko.SplitTypeJacquet (J0 blkOf red_mem_parabolic_iff residue_eq_zero_iff_val)
open BaseChange.CyclicIwahoriSimpleCosets (integralTransvection red_integralTransvection)
open GeneralLinear.UpperTriangularMaximalSolvable (permutation_conjugate_transvection
  transvection_mem_upper)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "I₀" => J0 F (blkOf (singletons (m + 1)))
local notation "I" => @OpenSubgroup.toSubgroup σ.Extension _ D.topology (kpLiftedUpperIwahori σ D)
local notation "K" => D.lift.range
local notation "M" => leviPreimage (singletons (m + 1)) σ
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "q" => projection σ
local notation:max "p" w:max => sectionMap σ (permutation (m + 1) F w)

private theorem transvection_mem_upperIwahori {i j : Fin (m + 1)} (hij : i ≠ j) {z : F}
    (hz : valuation F z ≤ 1) (h : i < j ∨ valuation F z < 1) :
    GeneralLinear.transvectionUnit i j hij z ∈ I₀ := by
  let z₀ : Valuation.integer (valuation F) := ⟨z, (Valuation.mem_integer_iff _ _).mpr hz⟩
  let t := integralTransvection hij z₀
  apply (red_mem_parabolic_iff (B := singletons (m + 1)) t).mp
  apply (BlockShape.singletons_mem_parabolic_iff _ _).mpr
  rw [red_integralTransvection]
  obtain hlt | hsmall := h
  · exact transvection_mem_upper hlt _
  · have hres : IsLocalRing.residue _ z₀ = 0 := (residue_eq_zero_iff_val z₀.property).mpr hsmall
    rw [hres, show GeneralLinear.transvectionUnit i j hij
        (0 : IsLocalRing.ResidueField (FML.ringOfIntegers F)) = 1 from
      Units.ext (Matrix.transvection_zero i j)]
    exact (GeneralLinear.upperTriangularSubgroup (m + 1)
      (IsLocalRing.ResidueField (FML.ringOfIntegers F))).one_mem

private theorem conjugate_mem_liftedUpperIwahori_of_transvection
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (w : W) {a : σ.Extension} (ha : a ∈ K)
    {i j : Fin (m + 1)} (hij : i ≠ j) {z : F}
    (haq : q a = GeneralLinear.transvectionUnit i j hij z) (hz : valuation F z ≤ 1)
    (h : w⁻¹ i < w⁻¹ j ∨ valuation F z < 1) :
    (p w)⁻¹ * a * (p w) ∈ I := by
  have hw := permutationSection_mem_range hD w
  have hK : (p w)⁻¹ * a * (p w) ∈ K := (K).mul_mem ((K).mul_mem ((K).inv_mem hw) ha) hw
  refine ⟨hK, ?_⟩
  change q ((p w)⁻¹ * a * (p w)) ∈ I₀
  rw [map_mul, map_mul, map_inv, projection_sectionMap, haq, permutation_inv,
    show permutation (m + 1) F w = (permutation (m + 1) F w⁻¹)⁻¹ by
      rw [permutation_inv, inv_inv], permutation_conjugate_transvection]
  exact transvection_mem_upperIwahori (w⁻¹.injective.ne hij) hz h

private theorem smallBall_eq_preimage_integer {π : Fˣ} (hπ : FML.ord F (π : F) = 1) :
    {z : F | valuation F z < 1} =
      (fun z : F => (π : F)⁻¹ * z) ⁻¹' ((valuation F).integer : Set F) := by
  have h := isUniformizingElement_of_ord_eq_one hπ
  ext z
  change valuation F z < 1 ↔ valuation F ((π : F)⁻¹ * z) ≤ 1
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨e, he⟩ := h.2 z hz
  have hv := GeneralLinear.Iwasawa.valuation_pos (valuation F) π
  rw [map_mul, map_inv₀, he,
    ← zpow_neg_one (valuation F (π : F)), ← zpow_add₀ hv.ne',
    zpow_lt_one_iff_right_of_lt_one₀ hv h.1,
    zpow_le_one_iff_right_of_lt_one₀ hv h.1]
  omega

private theorem measureReal_smallBall [MeasurableSpace F] [BorelSpace F]
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1) (μ : Measure F) [μ.IsAddHaarMeasure] :
    μ.real {z : F | valuation F z < 1} =
      ((residueUnit F : ℝ≥0) : ℝ)⁻¹ * μ.real ((valuation F).integer : Set F) := by
  have ho : MeasurableSet ((valuation F).integer : Set F) :=
    (Valuation.isOpen_integer (v := valuation F)).measurableSet
  have hscale : (BaseChange.residueAbsoluteNNReal F (π : F)⁻¹)⁻¹ = (residueUnit F : ℝ≥0)⁻¹ := by
    have h := residueAbsoluteNNReal_zpow_inv hπ (-1)
    simpa only [zpow_neg_one, Units.val_inv_eq_inv_val] using h
  have hm : Measurable fun z : F => (π : F)⁻¹ * z :=
    (continuous_const.mul continuous_id).measurable
  rw [smallBall_eq_preimage_integer hπ, measureReal_def, ← Measure.map_apply hm ho,
    BaseChange.map_mul_residueAbsolute F μ _ (inv_ne_zero π.ne_zero),
    Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    hscale, NNReal.coe_inv]
  rfl

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)
  {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

local notation "s" => simpleReflection k k'
local notation "g" => p s
local notation:max "u" z:max => kpTransvectionLift σ hn hk z

variable {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)

include hA hσ hskew in
/-- The simple integrand at a Weyl coordinate is the spherical integrand times that coordinate,
with a correction on the valuation ring in ascent and on its maximal ideal in descent. -/
theorem scalarValue_simple_mul_permutation
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (hP : P.IsCanonicalTame σ D c)
    (f f₀ : letI := D.topology; (P.principalSeries hn).obj)
    (hf : letI := D.topology; f ∈ fixedVectors (P.principalSeries hn).obj.representation I)
    (hf₀ : letI := D.topology; f₀ ∈ fixedVectors (P.principalSeries hn).obj.representation K)
    (h₀ : P.scalarValue hn f₀ 1 = 1) (w : W) (z : F) :
    P.scalarValue hn f (g⁻¹ * (u z) * (p w)) =
      P.scalarValue hn f (p w) * P.scalarValue hn f₀ (g⁻¹ * (u z)) +
        if valuation F z < 1 ∨ (w⁻¹ k < w⁻¹ k' ∧ valuation F z ≤ 1) then
          P.scalarValue hn f (p (s * w)) - P.scalarValue hn f (p w) else 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  have hg : q g = permutation (m + 1) F s := projection_sectionMap σ _
  have hgK : g ∈ K := permutationSection_mem_range hD s
  have hright := (P.mem_fixedVectors_iff_scalarValue_mul f).mp hf
  by_cases hz : valuation F z < 1 ∨ (w⁻¹ k < w⁻¹ k' ∧ valuation F z ≤ 1)
  · have hz₁ : valuation F z ≤ 1 := hz.elim le_of_lt And.right
    have hwu : w⁻¹ k < w⁻¹ k' ∨ valuation F z < 1 := hz.elim Or.inr fun h => Or.inl h.1
    let b := (p w)⁻¹ * (u z) * (p w)
    have hb : b ∈ I := conjugate_mem_liftedUpperIwahori_of_transvection hD w
      (hD.kpTransvectionLift_mem hk hz₁) (ne_of_succ hk)
      (projection_kpTransvectionLift (σ := σ) hn hk z) hz₁ hwu
    have hginv : g⁻¹ = g := by
      apply inv_eq_of_mul_eq_one_right
      rw [permutationSection_mul hD, show s * s = 1 from Equiv.swap_mul_self _ _, map_one]
      rfl
    have he : g⁻¹ * (u z) * (p w) = (p (s * w)) * b := by
      rw [hginv, ← permutationSection_mul hD]
      dsimp only [b]
      group
    rw [he, hright b hb, ite_eq_left hz,
      P.scalarValue_inv_mul_kpTransvectionLift_of_mem_integer hk hD hf₀ hgK hz₁, h₀, mul_one]
    abel
  have hz₁ : 1 ≤ valuation F z := le_of_not_gt fun h => hz (Or.inl h)
  have hz₀ : z ≠ 0 := fun h => by simp [h] at hz₁
  have hpos : 0 < valuation F z := zero_lt_one.trans_le hz₁
  have hinv : valuation F z⁻¹ ≤ 1 := by rw [map_inv₀, inv_le_one₀ hpos]; exact hz₁
  have hwu : w⁻¹ k' < w⁻¹ k ∨ valuation F z⁻¹ < 1 := by
    by_cases hw : w⁻¹ k < w⁻¹ k'
    · right
      rw [map_inv₀, inv_lt_one₀ hpos]
      exact lt_of_not_ge (fun h => hz (Or.inr ⟨hw, h⟩))
    · left
      exact lt_of_le_of_ne (le_of_not_gt hw) (w⁻¹.injective.ne (ne_of_succ hk).symm)
  let l := kpRankOneLower σ hn hk g z
  have hlK : l ∈ K := mul_mem (mul_mem (inv_mem hgK) (hD.kpTransvectionLift_mem hk hinv)) hgK
  have hl : q l = GeneralLinear.transvectionUnit k' k (ne_of_succ hk).symm z⁻¹ := by
    simp only [l, kpRankOneLower, map_mul, map_inv, hg, projection_kpTransvectionLift]
    exact permutation_inv_conj_transvectionUnit_simple hk z⁻¹
  let b := (p w)⁻¹ * l * (p w)
  have hb : b ∈ I := conjugate_mem_liftedUpperIwahori_of_transvection hD w hlK
    (ne_of_succ hk).symm hl hinv hwu
  let τ : M := ⟨kpRankOneTorus σ hn hk g z, mem_leviPreimage_of_projection_eq_diagonalUnits
    (projection_kpRankOneTorus hn hk hg (Units.mk0 z hz₀))⟩
  have he : g⁻¹ * (u z) * (p w) = (u z⁻¹) * (τ.val * (p w)) * b := by
    rw [inv_mul_kpTransvectionLift_eq hn hk g z]
    dsimp only [τ, b, l]
    group
  let a := P.scalarValue hn f (p w)
  have hright₀ : ∀ i ∈ I, ∀ x, P.scalarValue hn (a • f₀) (x * i) =
      P.scalarValue hn (a • f₀) x := by
    intro i hi x
    simp only [P.scalarValue_smul, Pi.smul_apply, smul_eq_mul,
      P.scalarValue_mul_of_mem_fixedVectors hn hf₀ x hi.1]
  have hp : (p (1 : W)) = 1 := by rw [map_one]; rfl
  have ha : P.scalarValue hn f (p w) = P.scalarValue hn (a • f₀) (p (1 : W)) := by
    simp only [hp, P.scalarValue_smul, Pi.smul_apply, smul_eq_mul, h₀, mul_one, a]
  have hτ := P.scalarValue_torus_mul_permutation_eq hA hσ hskew hD hP hright hright₀ ha τ
  rw [hp, mul_one, P.scalarValue_smul, Pi.smul_apply, smul_eq_mul] at hτ
  have hu : u z⁻¹ ∈ kpWhittakerSubgroup σ D hn := kpUpperUnipotentLift_mem σ D hn _
  rw [he, hright b hb, P.scalarValue_unipotent_mul hn f hu,
    ite_eq_right hz, add_zero, P.scalarValue_inv_mul_kpTransvectionLift_eq_torus hk hD hf₀ hgK hinv]
  exact hτ

include hk hA hσ hskew in
/-- At the exceptional value of the simple-root character, the two Weyl coordinates of the
simple intertwiner at `w` and `sw` are equal. -/
theorem scalarValue_simple_eq_of_exceptional
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (hP : P.IsCanonicalTame σ D c)
    (hunit : ∀ a b : Fˣ, a ∈ FML.unitGroup F → b ∈ FML.unitGroup F → H a b = 1)
    (htest : ∀ (a : Fˣ) (e : ℤ), FML.ord F (a : F) = e → ¬ (n : ℤ) ∣ e →
      ∃ b ∈ FML.unitGroup F, H b a ≠ 1)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (hroot : (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π : ℂ) =
      ((residueUnit F : ℝ≥0) : ℂ)⁻¹)
    (hlt : ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π : ℂ)‖ < 1)
    (μ : @Measure F (borel F)) (hμ : letI : MeasurableSpace F := borel F; μ.IsAddHaarMeasure)
    (hg : q g = permutation (m + 1) F s)
    (J : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hJ : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μ) J)
    (f f₀ : letI := D.topology; (P.principalSeries hn).obj)
    (hf : letI := D.topology; f ∈ fixedVectors (P.principalSeries hn).obj.representation I)
    (hf₀ : letI := D.topology; f₀ ∈ fixedVectors (P.principalSeries hn).obj.representation K)
    (h₀ : P.scalarValue hn f₀ 1 = 1) (w : W) :
    (P.weylTwist hg).scalarValue hn (J f) (p w) =
      (P.weylTwist hg).scalarValue hn (J f) (p (s * w)) := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : μ.IsAddHaarMeasure := hμ
  let : TopologicalSpace σ.Extension := D.topology
  let O : Set F := (valuation F).integer
  let B : Set F := {z : F | valuation F z < 1}
  let ψ : F → ℂ := fun z => P.scalarValue hn f₀ (g⁻¹ * (u z))
  let x (v : W) := P.scalarValue hn f (p v)
  let a : ℂ := ((residueUnit F : ℝ≥0) : ℂ)⁻¹
  have hψ : Integrable ψ μ := by
    let e := @MeasurableEquiv.funUnique (GeneralLinear.InversionRoot s) F (simpleRootUnique hk) _
    have hPres : MeasurePreserving e (Measure.pi fun _ : GeneralLinear.InversionRoot s => μ) μ := by
      let : Unique (GeneralLinear.InversionRoot s) := simpleRootUnique hk
      convert measurePreserving_funUnique μ (GeneralLinear.InversionRoot s)
    apply (hPres.integrable_comp_emb e.measurableEmbedding).mp
    have hi := (integrable_kpInversionMeasure_iff hg μ _).mp (hJ f₀ 1).1
    convert hi using 1
    funext X
    change ψ (e X) = P.scalarValue hn f₀ (g⁻¹ * kpInversionLift σ hn s X * 1)
    rw [kpInversionLift_simpleReflection hn hk X, mul_one]
    rfl
  have hψvalue : (∫ z, ψ z ∂μ) = (μ.real O : ℂ) * (1 + a) := by
    have ha : 1 - a ≠ 0 := by
      intro he
      have he' : a = 1 := (sub_eq_zero.mp he).symm
      rw [hroot, ← show a = ((residueUnit F : ℝ≥0) : ℂ)⁻¹ from rfl, he', norm_one] at hlt
      exact (lt_irrefl _ hlt)
    have hh := P.integral_scalarValue_inv_mul_kpTransvectionLift hk hD hP hf₀ hg
      (permutationSection_mem_range hD s) H hA hσ hunit htest hπ hlt μ
    change (∫ z, ψ z ∂μ) = _ at hh
    rw [hroot, h₀, mul_one] at hh
    rw [hh]
    change (μ.real O : ℂ) * ((1 - a * a) / (1 - a)) = _
    rw [show 1 - a * a = (1 + a) * (1 - a) by ring, mul_div_cancel_right₀ _ ha]
  have hO : MeasurableSet O := (Valuation.isOpen_integer (v := valuation F)).measurableSet
  have hB : MeasurableSet B := by
    change MeasurableSet {z : F | valuation F z < 1}
    rw [smallBall_eq_preimage_integer hπ]
    exact hO.preimage (continuous_const.mul continuous_id).measurable
  have hformula (v : W) :
      (P.weylTwist hg).scalarValue hn (J f) (p v) = (μ.real O : ℂ) *
        ((1 + a) * x v + (if v⁻¹ k < v⁻¹ k' then 1 else a) * (x (s * v) - x v)) := by
    let A : Set F := if v⁻¹ k < v⁻¹ k' then O else B
    have hAset (z : F) : z ∈ A ↔ valuation F z < 1 ∨ (v⁻¹ k < v⁻¹ k' ∧ valuation F z ≤ 1) := by
      by_cases hv : v⁻¹ k < v⁻¹ k'
      · simp only [A, hv, ite_true, O, true_and]
        exact ⟨Or.inr, fun h => h.elim le_of_lt id⟩
      · simp only [A, hv, ite_false, B, Set.mem_ofPred_eq, false_and, or_false]
    have hAmeas : MeasurableSet A := by
      by_cases hv : v⁻¹ k < v⁻¹ k'
      · simpa only [A, ite_eq_left hv] using hO
      · simpa only [A, ite_eq_right hv] using hB
    have hAfin : μ A ≠ ⊤ := by
      have hsub : A ⊆ O := fun z hz => ((hAset z).mp hz).elim le_of_lt And.right
      exact ((measure_mono hsub).trans_lt
        (IsNonarchimedeanLocalField.isCompact_closedBall F 1).measure_lt_top).ne
    have hAmass : (μ.real A : ℂ) = (μ.real O : ℂ) * (if v⁻¹ k < v⁻¹ k' then 1 else a) := by
      by_cases hv : v⁻¹ k < v⁻¹ k'
      · simp only [A, ite_eq_left hv, mul_one]
      · simp only [A, ite_eq_right hv, B, measureReal_smallBall hπ μ, Complex.ofReal_mul,
          Complex.ofReal_inv, O, a, mul_comm]
    have hfun (z : F) : P.scalarValue hn f (g⁻¹ * (u z) * (p v)) =
        x v * ψ z + A.indicator (fun _ => x (s * v) - x v) z := by
      classical
      rw [Set.indicator_apply, hAset]
      have he := P.scalarValue_simple_mul_permutation hk hA hσ hskew hD hP f f₀ hf hf₀ h₀ v z
      by_cases hz : valuation F z < 1 ∨ (v⁻¹ k < v⁻¹ k' ∧ valuation F z ≤ 1)
      · simpa only [ite_eq_left hz] using he
      · simpa only [ite_eq_right hz] using he
    have hind : Integrable (A.indicator (fun _ => x (s * v) - x v)) μ :=
      (integrable_indicator_iff hAmeas).mpr (integrableOn_const hAfin)
    rw [(hJ f (p v)).2, P.integral_kpInversionMeasure_simple hn hk hg μ]
    unfold simpleScalar
    rw [funext hfun, integral_add (hψ.const_mul _) hind, integral_const_mul, hψvalue,
      integral_indicator_const _ hAmeas]
    change x v * ((μ.real O : ℂ) * (1 + a)) + (μ.real A : ℂ) * _ = _
    rw [hAmass]
    ring
  have hs : s * (s * w) = w := by rw [← mul_assoc, show s * s = 1 from Equiv.swap_mul_self _ _, one_mul]
  have hsw₁ : (s * w)⁻¹ k = w⁻¹ k' := by
    simp [simpleReflection, mul_inv_rev, Equiv.Perm.mul_apply]
  have hsw₂ : (s * w)⁻¹ k' = w⁻¹ k := by
    simp [simpleReflection, mul_inv_rev, Equiv.Perm.mul_apply]
  rw [hformula w, hformula (s * w), hs, hsw₁, hsw₂]
  rcases lt_or_gt_of_ne (w⁻¹.injective.ne (ne_of_succ hk)) with hw | hw
  · rw [ite_eq_left hw, ite_eq_right (not_lt_of_gt hw)]
    ring
  · rw [ite_eq_right (not_lt_of_gt hw), ite_eq_left hw]
    ring

end KPPrincipalSeriesCharacter

end Langlands.KazhdanPatterson
