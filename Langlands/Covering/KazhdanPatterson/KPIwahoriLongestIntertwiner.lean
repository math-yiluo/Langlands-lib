import Langlands.Covering.KazhdanPatterson.KPIwahoriRankOne
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageKernels
import Langlands.Covering.KazhdanPatterson.KPSphericalIntertwinerProof

/-! # The longest standard intertwiner on the upper Iwahori fixed space -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000

open MeasureTheory
open scoped NNReal

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutation simpleReflection permutationInversionCount permutationInversionCount_inv)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear.PositiveSpherical (residueUnit residueUnit_val)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "I" => @OpenSubgroup.toSubgroup σ.Extension _ D.topology (kpLiftedUpperIwahori σ D)
local notation "K" => D.lift.range
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "w₀" => (Fin.revPerm : W)
local notation "q" => projection σ
local notation:max "p" w:max => sectionMap σ (permutation (m + 1) F w)

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hunit : ∀ a b : Fˣ, a ∈ FML.unitGroup F → b ∈ FML.unitGroup F → H a b = 1)
  (htest : ∀ (a : Fˣ) (e : ℤ), FML.ord F (a : F) = e → ¬ (n : ℤ) ∣ e →
    ∃ b ∈ FML.unitGroup F, H b a ≠ 1)

include hskew hunit htest in
private theorem scalarValue_longest_eq_simple_mul
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (hP : P.IsCanonicalTame σ D c)
    (hexc : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (μ : @Measure F (borel F)) (hμ : letI : MeasurableSpace F := borel F; μ.IsAddHaarMeasure)
    {u : W} (hu : u = w₀) {g₀ : σ.Extension} (hg₀ : q g₀ = permutation (m + 1) F u)
    (hg₀K : g₀ ∈ K) (J : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg₀))
    (hJ : HasKPIntertwiningIntegral hn P hg₀ (kpInversionMeasure D hn hg₀ μ) J)
    (f : letI := D.topology; (P.principalSeries hn).obj)
    (hf : letI := D.topology; f ∈ fixedVectors (P.principalSeries hn).obj.representation I)
    (i : Fin m) (w : W) :
    (P.weylTwist hg₀).scalarValue hn (J f) (p w) =
      (P.weylTwist hg₀).scalarValue hn (J f) (p (simpleSwap i * w)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let s := simpleSwap i
  let g := p s
  have hg : q g = permutation (m + 1) F s := projection_sectionMap σ _
  have hgK : g ∈ K := permutationSection_mem_range hD s
  have hss : s * s = 1 := Equiv.swap_mul_self _ _
  obtain ⟨v, rfl⟩ : ∃ v, u = s * v := ⟨s * u, by rw [← mul_assoc, hss, one_mul]⟩
  have hv : v = s * w₀ := by rw [← hu, ← mul_assoc, hss, one_mul]
  have hvInv : v⁻¹ = w₀ * s := by
    rw [hv, mul_inv_rev]
    simp only [s, simpleSwap, Equiv.Perm.inv_def, Fin.revPerm_symm, Equiv.symm_swap]
  obtain ⟨g₂, rfl⟩ : ∃ g₂, g₀ = g * g₂ := ⟨g⁻¹ * g₀, by group⟩
  have hg₂ : q g₂ = permutation (m + 1) F v := by
    have h := hg₀
    rw [map_mul, map_mul, hg] at h
    exact mul_left_cancel h
  have hg₂K : g₂ ∈ K := by
    have h := mul_mem (inv_mem hgK) hg₀K
    rwa [inv_mul_cancel_left] at h
  have hlen : permutationInversionCount (m + 1) (s * v) =
      permutationInversionCount (m + 1) s + permutationInversionCount (m + 1) v := by
    rw [hu, ← permutationInversionCount_inv v, hvInv]
    exact (permutationInversionCount_revPerm_mul_add s).symm.trans (Nat.add_comm _ _)
  have hPow₂ : P.PowerRootCondition hn π v := P.powerRootCondition_of_norm hn H c hA hσ
    fun _ _ hab _ =>
      norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter σ H c hA hσ _ hexc hπ hab
  obtain ⟨J₂, hJ₂⟩ :=
    exists_hasKPIntertwiningIntegral_coordinate hn μ hμ hπ _ v rfl P g₂ hg₂ hPow₂
  let Q := P.weylTwist hg₂
  have hQ : Q.IsCanonicalTame σ D c := hP.weylTwist hg₂ hg₂K
  have hlt (a b : Fin (m + 1)) (h : s b < s a) : v.symm a < v.symm b := by
    change v⁻¹ a < v⁻¹ b
    simpa only [hvInv, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev] using h
  have hRoot₁ : Q.PowerRootCondition hn π s :=
    Q.powerRootCondition_of_norm hn H c hA hσ fun a b _ hab =>
      norm_kpRootPowerCharacter_weylTwist_lt_one H c hA hσ hexc hg₂ hπ (hlt a b hab)
  obtain ⟨J₁, hJ₁⟩ :=
    exists_hasKPIntertwiningIntegral_coordinate hn μ hμ hπ _ s rfl Q g hg hRoot₁
  have hcomp := hasKPIntertwiningIntegral_comp_succ hn P hg hg₂ hg₀ hlen μ hμ
    (isKPIntertwiningHaarMeasure_kpInversionMeasure hn hg μ hμ)
    (isKPIntertwiningHaarMeasure_kpInversionMeasure hn hg₂ μ hμ)
    (isKPIntertwiningHaarMeasure_kpInversionMeasure hn hg₀ μ hμ) J₂ J₁ hJ₂ hJ₁
  have hJf := map_mem_fixedVectors_of_intertwiner J₂ hf
  obtain ⟨f₀, hf₀, _⟩ := KPPrincipalSeriesCharacter.existsUnique_scalarValue_eq_one
    σ D hn H c hA hσ hskew (Nat.succ_pos m) hD Q hQ
  have hdesc : s i.succ < s i.castSucc := by
    simpa only [s, simpleSwap, Equiv.swap_apply_right, Equiv.swap_apply_left] using
      Fin.castSucc_lt_succ (i := i)
  have hdiff : ((v.symm i.succ).val : ℤ) - (v.symm i.castSucc).val = 1 := by
    change ((v⁻¹ i.succ).val : ℤ) - (v⁻¹ i.castSucc).val = 1
    simp only [hvInv, Equiv.Perm.mul_apply, s, simpleSwap, Equiv.swap_apply_right,
      Equiv.swap_apply_left, Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    have hi := i.isLt
    omega
  have hQR : (kpRootPowerCharacter σ H c n hA hσ Q.centralCharacter i.castSucc i.succ π : ℂ) =
      ((residueUnit F : ℝ≥0) : ℂ)⁻¹ := by
    change (kpRootPowerCharacter σ H c n hA hσ (kpWeylTwist σ hg₂ P.centralCharacter)
      i.castSucc i.succ π : ℂ) = _
    rw [kpRootPowerCharacter_kpWeylTwist_of_isKPExceptionalCharacter σ H c hA hσ _ hexc hg₂,
      hdiff, kpAbsoluteValueCharacter_zpow_apply_of_ord_one hπ]
    simp only [zpow_neg, zpow_one, Complex.ofReal_inv, residueUnit_val, NNReal.coe_natCast]
  rw [HasKPIntertwiningIntegral.unique hn hJ hcomp, scalarValue_eqRec_comp hn,
    scalarValue_eqRec_comp hn]
  exact Q.scalarValue_simple_eq_of_exceptional (k := i.castSucc) (k' := i.succ) rfl hA hσ hskew hD
    hQ hunit htest hπ hQR
    (norm_kpRootPowerCharacter_weylTwist_lt_one H c hA hσ hexc hg₂ hπ (hlt _ _ hdesc))
    μ hμ hg J₁ hJ₁ (J₂ f) f₀.val hJf f₀.property hf₀ w

include hskew hunit htest in
/-- The longest standard intertwiner at an exceptional character takes upper-Iwahori fixed
vectors into the line fixed by the lifted integral level. -/
theorem longestIntertwiner_mem_fixedVectors
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (hP : P.IsCanonicalTame σ D c)
    (hexc : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (μ : @Measure F (borel F)) (hμ : letI : MeasurableSpace F := borel F; μ.IsAddHaarMeasure)
    {g₀ : σ.Extension} (hg₀ : q g₀ = permutation (m + 1) F w₀)
    (hg₀K : g₀ ∈ K) (J : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg₀))
    (hJ : HasKPIntertwiningIntegral hn P hg₀ (kpInversionMeasure D hn hg₀ μ) J)
    (f : letI := D.topology; (P.principalSeries hn).obj)
    (hf : letI := D.topology; f ∈ fixedVectors (P.principalSeries hn).obj.representation I) :
    letI := D.topology
    J f ∈ fixedVectors ((P.weylTwist hg₀).principalSeries hn).obj.representation K := by
  let : TopologicalSpace σ.Extension := D.topology
  let R := P.weylTwist hg₀
  let x (w : W) := R.scalarValue hn (J f) (p w)
  have hx (i : Fin m) (w : W) : x w = x (simpleSwap i * w) :=
    P.scalarValue_longest_eq_simple_mul hA hσ hskew hunit htest hD hP hexc hπ μ hμ rfl
      hg₀ hg₀K J hJ f hf i w
  have hword (l : List (Fin m)) : x (l.map simpleSwap).prod = x 1 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ← hx]
      exact ih
  have hconst (w : W) : x w = x 1 := (congrArg x (weylReducedWord_prod w)).symm.trans
    (hword (weylReducedWord w))
  have hR : R.IsCanonicalTame σ D c := hP.weylTwist hg₀ hg₀K
  obtain ⟨f₀, hf₀, _⟩ := KPPrincipalSeriesCharacter.existsUnique_scalarValue_eq_one
    σ D hn H c hA hσ hskew (Nat.succ_pos m) hD R hR
  have hsph : ∀ w : W, R.scalarValue hn f₀.val (p w) = 1 := by
    intro w
    have h := R.scalarValue_mul_of_mem_fixedVectors hn f₀.property 1
      (permutationSection_mem_range hD w)
    simpa only [one_mul, hf₀] using h
  have hK : x 1 • f₀.val ∈ fixedVectors (R.principalSeries hn).obj.representation K :=
    Submodule.smul_mem _ _ f₀.property
  have hI : x 1 • f₀.val ∈ fixedVectors (R.principalSeries hn).obj.representation I := by
    apply (R.mem_fixedVectors_iff_scalarValue_mul _).mpr
    intro j hj y
    exact R.scalarValue_mul_of_mem_fixedVectors hn hK y hj.1
  have heq : J f = x 1 • f₀.val := by
    apply R.eq_of_scalarValue_permutation hA hσ hskew hD hR
      (map_mem_fixedVectors_of_intertwiner J hf) hI
    intro w
    rw [R.scalarValue_smul, Pi.smul_apply, smul_eq_mul, hsph, mul_one]
    exact hconst w
  rw [heq]
  exact hK

end KPPrincipalSeriesCharacter

end Langlands.KazhdanPatterson
