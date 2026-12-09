import Langlands.AllField.Representation.Jacquet.Parabolic
import Langlands.BaseChange.CompactJacquetObtuseCutoff
import Langlands.BaseChange.KappaCharacterCovariance
import Langlands.BaseChange.KappaIwahoriConstantTerm
import Langlands.BaseChange.KappaNormalizedJacquetLocalCharacter
import Langlands.BaseChange.UnramifiedDeterminant
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Obtuse Jacquet trace vanishing for Iwahori tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet Correspondence GeneralLinear Geometric HarmonicAnalysis
  JacquetLanglands MeasureTheory ParabolicConstantTerm TwistedVanDijk Unramified

universe u uV

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ} (B : BlockShape (n + 1))
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (κ : F.Carrierˣ →* Circle) (hκ : Continuous κ)
  (A : Module.End ℂ V) (hA : IsKappaIntertwiner κ ρ A)

local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "M" => B.Levi F.Carrier
local notation "T" => LocalFieldData.ofInstances F.Carrier
local notation "I" => J0 F.Carrier (blkOf (BlockShape.singletons (n + 1)))
local notation "K" => standardMaximalCompact F.Carrier (n + 1)
local notation "K_M" => Subgroup.comap (B.leviEmbedding F.Carrier) K
local notation "ρJ" => LocalFieldData.normalizedJacquet T B ρ
local notation "AJ" => kappaNormalizedJacquetEnd B hA
local notation "μ" => orbitalDescentLeviHaar F.Carrier B
local notation "cut" => SchwartzBruhat.cutoff (isClopen_compactJacquetObtuseSet (F := F.Carrier) B)

private theorem mem_compactJacquetObtuseSet_conj_iff (l m : M) :
    l * m * l⁻¹ ∈ compactJacquetObtuseSet B ↔ m ∈ compactJacquetObtuseSet B := by
  have hdet : (fun i => determinant ((l * m * l⁻¹) i)) = fun i => determinant (m i) := by
    funext i
    change determinant (l i * m i * (l i)⁻¹) = determinant (m i)
    rw [map_mul, map_mul, map_inv, mul_comm (determinant (l i)) (determinant (m i)),
      mul_inv_cancel_right]
  change (fun i => determinant ((l * m * l⁻¹) i)) ∈ compactJacquetObtuseDeterminants B ↔ _
  rw [hdet]
  rfl

private theorem mem_compactJacquetObtuseSet_mul_left_iff {l : M} (hl : l ∈ K_M) (m : M) :
    l * m ∈ compactJacquetObtuseSet B ↔ m ∈ compactJacquetObtuseSet B := by
  have hblock := (leviEmbedding_mem_integralGL_iff B l).mp hl
  have horders : (fun i => (T).ord (determinant ((l * m) i) : F.Carrier)) =
      fun i => (T).ord (determinant (m i) : F.Carrier) := by
    funext i
    have h := determinantOrderHom_eq_one_of_mem_compact F.Carrier (B.size i)
      (standardMaximalCompact F.Carrier (B.size i))
      (isCompact_standardMaximalCompact F.Carrier (B.size i)) (hblock i)
    change (determinantOrderHom F.Carrier (B.size i) (l i * m i)).toAdd =
      (determinantOrderHom F.Carrier (B.size i) (m i)).toAdd
    rw [map_mul, h, one_mul]
  change (fun i => (T).ord (determinant ((l * m) i) : F.Carrier)) ∈ compactJacquetObtuseOrders B ↔ _
  rw [horders]
  rfl

/-- In the absence of Levi Iwahori fixed vectors, the obtuse cutoff of the weighted
constant term of a bi-Iwahori invariant test has zero normalized Jacquet trace. -/
def KappaIwahoriObtuseTraceVanishingStatement : Prop :=
  (∀ k ∈ K, κ (determinant k) = 1) →
  ∀ (hJ : IsAdmissible ρJ), fixedVectors ρJ (standardLeviIwahori F.Carrier B) = ⊥ →
    ∀ (f : SchwartzBruhat G), f ∈ Hecke.TestFunction.biInvariant I I →
      twistedDistribution μ ρJ hJ AJ (cut (kappaParabolicConstantTerm F.Carrier B κ hκ f)) = 0

set_option maxHeartbeats 800000 in
theorem kappaIwahoriObtuseTraceVanishing : KappaIwahoriObtuseTraceVanishingStatement F B ρ κ hκ A hA := by
  intro hκK hJ hfix f hf
  let D := twistedDistribution μ ρJ hJ AJ
  refine kappaIwahoriConstantTermVanishing F.Carrier B κ hκ hκK f hf (D.comp cut) ?_ ?_
  · intro l hl ψ
    let e := Distribution.conjugationHomeomorph l
    have hcut : cut (Hecke.TestFunction.pullback e ψ) = Hecke.TestFunction.pullback e (cut ψ) := by
      apply schwartzBruhat_ext
      intro m
      change (compactJacquetObtuseSet B).indicator (fun x => ψ (e x)) m =
        (compactJacquetObtuseSet B).indicator ψ (e m)
      have hm : e m ∈ compactJacquetObtuseSet B ↔ m ∈ compactJacquetObtuseSet B :=
        mem_compactJacquetObtuseSet_conj_iff F B l m
      by_cases h : m ∈ compactJacquetObtuseSet B
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hm.mpr h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hm.mp h)]
    have hcompact : IsCompact (K_M : Set M) := by
      convert (leviIntegralCompacts F.Carrier B).isCompact using 1
      rw [coe_leviIntegralCompacts]
      ext m
      exact leviEmbedding_mem_integralGL_iff B m
    have hmod : Distribution.renardModular l = 1 :=
      (Distribution.RenardModular.regularity M).2.2.2 K_M hcompact l hl
    let χ := (kappaDeterminantCharacter κ (n + 1)).comp (B.leviEmbedding F.Carrier)
    have hχ : (χ l : ℂ) = 1 := by
      change ((kappaDeterminantCharacter κ (n + 1) (B.leviEmbedding F.Carrier l)) : ℂ) = 1
      rw [coe_kappaDeterminantCharacter, hκK _ hl, Circle.coe_one]
    have hcov := twistedDistribution_kappaConjugation μ (χ := χ) (hρ := hJ)
      (kappaNormalizedJacquetEnd_covariance B hA (LocalFieldData.leviModulus T B) l) (cut ψ)
    change D (Hecke.TestFunction.pullback e (cut ψ)) = _ at hcov
    change D (cut (Hecke.TestFunction.pullback e ψ)) = D (cut ψ)
    rw [hcut, hcov, hmod, hχ, NNReal.coe_one, Complex.ofReal_one, one_mul, one_mul]
  · intro ψ hψ
    let I_M := standardLeviIwahori F.Carrier B
    have hinv : cut ψ ∈ Hecke.TestFunction.biInvariant I_M ⊥ := by
      refine ⟨fun l m => ?_, fun l m => ?_⟩
      · have hl := (mem_Kint_iff _).mp (J0_le_Kint _ l.property)
        have hlK : (l : M) ∈ K_M := by
          change B.leviEmbedding F.Carrier l ∈ K
          rw [standardMaximalCompact, Langlands.GeneralLinearGroup.mem_integralSubgroup]
          simpa only [Valuation.mem_integer_iff] using hl
        have hm := mem_compactJacquetObtuseSet_mul_left_iff F B hlK m
        change (compactJacquetObtuseSet B).indicator ψ (l.val * m) =
          (compactJacquetObtuseSet B).indicator ψ m
        by_cases h : m ∈ compactJacquetObtuseSet B
        · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h]
          exact hψ _ l.property m
        · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h]
      · have hl : (l : M) = 1 := Subgroup.mem_bot.mp l.property
        rw [hl, mul_one]
    have hact : Hecke.integratedAction μ ρJ hJ.1 (cut ψ) = 0 := by
      apply LinearMap.range_eq_bot.mp
      rw [← le_bot_iff, ← hfix]
      exact Hecke.integratedAction_range_le_fixedVectors μ ρJ hJ.1 hinv
    change D (cut ψ) = 0
    rw [twistedDistribution_apply]
    refine (congrArg FiniteRankEnd.trace (Subtype.ext ?_)).trans (map_zero _)
    change (Hecke.integratedAction μ ρJ hJ.1 (cut ψ)).comp AJ = 0
    rw [hact, LinearMap.zero_comp]

end Langlands.BaseChange
