import Langlands.AllField.Representation.Induction.SingleBlock
import Langlands.BaseChange.CompactJacquetChamberTrace
import Langlands.BaseChange.CompactJacquetCoarseningIntegral
import Langlands.BaseChange.CompactJacquetSingleSlope
import Langlands.BaseChange.CyclicInductionFieldUnitMatching
import Langlands.BaseChange.KappaCompactAverageTrace
import Langlands.BaseChange.KappaCompactConstantTermCovariance
import Langlands.Representation.Aubert.WholeShape

/-! # The single-block compact Jacquet integral as an ambient twisted trace -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Correspondence GeneralLinear HarmonicAnalysis JacquetLanglands MeasureTheory
  ParabolicConstantTerm TwistedVanDijk Unramified _root_.Topology

universe u uV

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ}
  (B : BlockShape (n + 1))

local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "M" => B.Levi F.Carrier
local notation "K" => standardMaximalCompact F.Carrier (n + 1)
local notation "T" => LocalFieldData.ofInstances F.Carrier
local notation "ν" => orbitalDescentLeviHaar F.Carrier B
local notation "S" => compactJacquetSingleSlopeSet (F := F.Carrier) (n + 1)

section SingleBlock

variable (hB : B.length = 1)

local notation "e" => B.singleBlockLeviEquivContinuous hB F.Carrier

private theorem singleBlockRegularSingleSlope_preimage (m : M) :
    m ∈ compactJacquetRegularSingleSlopeLevi B ↔ e m ∈ S ∧ IsRegularSemisimple (e m) := by
  classical
  have hreg (i : Fin B.length) : IsRegularSemisimple (e m) ↔ IsRegularSemisimple (m i) := by
    change (B.leviEmbedding F.Carrier m).val.charpoly.Separable ↔ (m i).val.charpoly.Separable
    rw [charpoly_leviEmbedding, Finset.prod_eq_single i]
    · intro j _ hj
      exact (hj ((B.eq_singleBlockIndex hB j).trans (B.eq_singleBlockIndex hB i).symm)).elim
    · exact fun hi => (hi (Finset.mem_univ _)).elim
  have hslope (i : Fin B.length) :
      e m ∈ S ↔ m i ∈ compactJacquetSingleSlopeSet (B.size i) := by
    apply exists_congr
    intro a
    have hs := mem_compactSlopeSet_iff_leviProjection B (B.leviInParabolic F.Carrier m) a⁻¹ (n + 1)
    rw [B.leviProjection_section] at hs
    have he := congrArg (fun b => m i ∈ compactSlopeSet (B.size i) a⁻¹ b)
      (B.singleBlock_size hB i).symm
    refine (hs.trans ⟨fun h => h i, fun h j => ?_⟩).trans (Iff.of_eq he)
    have hj := (B.eq_singleBlockIndex hB j).trans (B.eq_singleBlockIndex hB i).symm
    subst j
    exact h
  exact ⟨fun h => ⟨(hslope (B.singleBlockIndex hB)).mpr (h _).1,
    (hreg (B.singleBlockIndex hB)).mpr (h _).2⟩,
    fun h i => ⟨(hslope i).mp h.1, (hreg i).mp h.2⟩⟩

private theorem singleBlock_map_leviHaar (μ : Measure G) [μ.IsHaarMeasure]
    (hμ : μ (K : Set G) = 1) :
    Measure.map e ν = μ := by
  have := (e).isHaarMeasure_map ν
  apply haar_eq_of_standardMaximalCompact _ μ _ hμ
  rw [Measure.map_apply (f := (e : M → G)) (e).continuous.measurable
    (isOpen_standardMaximalCompact F.Carrier (n + 1)).measurableSet]
  have hpre : (e) ⁻¹' (K : Set G) = {m | ∀ i, m i ∈ standardMaximalCompact F.Carrier (B.size i)} :=
    Set.ext (leviEmbedding_mem_integralGL_iff B)
  rw [hpre]
  exact orbitalDescentLeviHaar_integral F.Carrier B

variable (κ : F.Carrierˣ →* Circle) (hκ : Continuous κ)

local notation "fK" => kappaCompactAverage F.Carrier κ hκ (standardCompactHaar F.Carrier (n + 1))
local notation "fJ" => kappaParabolicConstantTerm F.Carrier B κ hκ

private theorem singleBlock_kappaConstantTerm (f : SchwartzBruhat G) (m : M) :
    fJ f m = fK f (e m) := by
  rw [kappaParabolicConstantTerm_apply_average, LocalFieldData.singleBlock_leviHalfModulus T B hB,
    Units.val_one, one_mul]
  let U := B.unipotentSubgroup F.Carrier
  let η := orbitalDescentRadicalHaar (E := F.Carrier) B
  let d := B.unipotentAmbientEquivContinuous F.Carrier
  have := B.subsingleton_unipotentRadical F.Carrier hB.le
  have hu (u : U) : u = 1 := d.symm.injective (Subsingleton.elim _ _)
  have hK : {u : U | u.val ∈ integralGL F.Carrier (n + 1)} = Set.univ := by
    ext u
    rw [hu u]
    change ((1 : G) ∈ integralGL F.Carrier (n + 1)) ↔ True
    exact iff_true_intro (integralGL F.Carrier (n + 1)).one_mem
  have hη : η Set.univ = 1 := by
    rw [← hK]
    exact orbitalDescentRadicalHaar_integral B
  change (∫ u : U, fK f (B.leviEmbedding F.Carrier m * u.val) ∂η) = _
  calc
    _ = ∫ _ : U, fK f (e m) ∂η := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      rw [hu u]
      exact congrArg (fK f) (mul_one _)
    (∫ _ : U, fK f (e m) ∂η) = fK f (e m) := by
      rw [integral_const, Measure.real, hη, ENNReal.toReal_one, one_smul]

end SingleBlock

variable (κ : F.Carrierˣ →* Circle) (hκ : Continuous κ)

local notation "fK" => kappaCompactAverage F.Carrier κ hκ (standardCompactHaar F.Carrier (n + 1))
local notation "fJ" => kappaParabolicConstantTerm F.Carrier B κ hκ

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (hρ : IsAdmissible ρ) (A : Module.End ℂ V) (hA : IsKappaIntertwiner κ ρ A)

local notation "ρJ" => LocalFieldData.normalizedJacquet T B ρ
local notation "AJ" => kappaNormalizedJacquetEnd B hA

/-- In the single-block Levi the surviving regular single-slope integral is the ambient
twisted trace of the cutoff of the original test. -/
def CompactJacquetOneBlockTraceStatement : Prop :=
  B.length = 1 →
  ∀ (hJ : IsAdmissible ρJ) (Θ : M → ℂ), IsTwistedCharacterFunction ρJ hJ AJ Θ →
    ∀ (μ : Measure G) [μ.IsHaarMeasure], μ (K : Set G) = 1 →
      ∀ f : SchwartzBruhat G,
        (∫ m in compactJacquetRegularSingleSlopeLevi B, fJ f m * Θ m ∂ν) =
          twistedDistribution μ ρ hρ A
            (SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen n) f)

set_option maxHeartbeats 1300000 in
theorem compactJacquetOneBlockTrace :
    CompactJacquetOneBlockTraceStatement F B κ hκ ρ hρ A hA := by
  intro hB hJ Θ hΘ μ _ hμ f
  let e := B.singleBlockLeviEquivContinuous hB F.Carrier
  let hS := compactJacquetSingleSlopeClopen (F := F.Carrier) n
  let ψ := SchwartzBruhat.cutoff hS (fK f)
  let t := Hecke.TestFunction.pullback (e).toHomeomorph ψ
  have hmap := singleBlock_map_leviHaar F B hB μ hμ
  have hReg := (regularSemisimpleOpenConull F.Carrier (n + 1)).1
  have hRegAE : ∀ᵐ m ∂ν, IsRegularSemisimple (e m) := by
    apply ae_iff.mpr
    change ν ((e) ⁻¹' {g : G | IsRegularSemisimple g}ᶜ) = 0
    rw [← Measure.map_apply (f := (e : M → G)) (e).continuous.measurable
      hReg.measurableSet.compl, hmap]
    exact (regularSemisimpleOpenConull F.Carrier (n + 1)).2 μ
  have hM : MeasurableSet (compactJacquetRegularSingleSlopeLevi (F := F.Carrier) B) := by
    have he : compactJacquetRegularSingleSlopeLevi (F := F.Carrier) B =
        (e) ⁻¹' (S ∩ {g : G | IsRegularSemisimple g}) :=
      Set.ext (singleBlockRegularSingleSlope_preimage F B hB)
    rw [he]
    exact (hS.2.measurableSet.inter hReg.measurableSet).preimage (e).continuous.measurable
  let E := Aubert.singleBlockJacquetEquiv F F.canonicalTopologicalData B hB ρ
  let E' : Representation.Equiv ρJ (ρ.comp (e).toMonoidHom) :=
    Representation.Equiv.mk E.toLinearEquiv (by
      intro m
      apply LinearMap.ext
      intro q
      obtain ⟨v, rfl⟩ := B.jacquetMk_surjective ρ q
      change E (ρJ m (B.jacquetMk ρ v)) = ρ (e m) (E (B.jacquetMk ρ v))
      rw [LocalFieldData.normalizedJacquet_mk, LocalFieldData.singleBlock_leviModulus T B hB]
      simp only [Units.val_one, NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one, inv_one,
        one_smul, E, Aubert.singleBlockJacquetEquiv_mk]
      rfl)
  have hA' : E'.toLinearEquiv.conj AJ = A := by
    apply LinearMap.ext
    intro v
    have hv : E'.toLinearEquiv (B.jacquetMk ρ v) = v :=
      Aubert.singleBlockJacquetEquiv_mk F F.canonicalTopologicalData B hB ρ v
    nth_rw 1 [← hv]
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, kappaNormalizedJacquetEnd_mk]
    exact Aubert.singleBlockJacquetEquiv_mk F F.canonicalTopologicalData B hB ρ (A v)
  have hP := isAdmissible_comp_continuousMulEquiv ρ (e) hρ
  have ht : Hecke.TestFunction.pullback (e).symm.toHomeomorph t = ψ := by
    apply schwartzBruhat_ext
    intro g
    change ψ (e ((e).symm g)) = ψ g
    rw [ContinuousMulEquiv.apply_symm_apply]
  have htrans :
      twistedDistribution ν (ρ.comp (e).toMonoidHom) hP A t =
        twistedDistribution μ ρ hρ A ψ := by
    have h := twistedDistribution_comp_equiv (e) ν ρ hρ hP A t
    rw [ht] at h
    subst μ
    exact h
  calc
    _ = ∫ m, t m * Θ m ∂ν := by
      rw [← integral_indicator hM]
      apply integral_congr_ae
      filter_upwards [hRegAE] with m hr
      have hm := (singleBlockRegularSingleSlope_preimage F B hB m).trans
        (and_iff_left hr)
      have he : t m = Set.indicator S (fK f) (e m) := rfl
      rw [he]
      by_cases hg : e m ∈ S
      · rw [Set.indicator_of_mem (hm.mpr hg), Set.indicator_of_mem hg,
          singleBlock_kappaConstantTerm F B hB κ hκ]
      · rw [Set.indicator_of_notMem (fun hx => hg (hm.mp hx)),
          Set.indicator_of_notMem hg, zero_mul]
    _ = twistedDistribution ν ρJ hJ AJ t := ((hΘ.apply_haar ν).2 t).symm
    _ = twistedDistribution ν (ρ.comp (e).toMonoidHom) hP A t := by
      rw [← twistedDistribution_eq_of_equivalent ν hJ hP E' AJ, hA']
    _ = twistedDistribution μ ρ hρ A ψ := htrans
    _ = _ := by
      rw [show ψ = fK (SchwartzBruhat.cutoff hS f) from
        (kappaCompactAverage_cutoff κ hκ _ hS
          (fun k g => mem_compactJacquetSingleSlopeSet_conj_iff k.val g) f).symm]
      exact twistedDistribution_kappaCompactAverage κ hκ hρ A hA μ _

end Langlands.BaseChange
