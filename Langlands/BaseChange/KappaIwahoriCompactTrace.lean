import Langlands.BaseChange.CompactJacquetTraceFormula
import Langlands.BaseChange.KappaIwahoriObtuseTrace
import Langlands.BaseChange.KappaLeviCharacterFiniteLength
import Langlands.BaseChange.StandardIwahoriJacquet
import Langlands.Representation.Classification.FiniteLengthProof

/-! # Compact twisted trace vanishing for Iwahori tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet Correspondence GeneralLinear Geometric HarmonicAnalysis
  JacquetLanglands MeasureTheory TwistedVanDijk Unramified

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V) (hρ : IsAdmissible ρ)
  (κ : F.Carrierˣ →* Circle) (A : Module.End ℂ V)

local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "I" => J0 F.Carrier (blkOf (BlockShape.singletons (n + 1)))
local notation "K" => standardMaximalCompact F.Carrier (n + 1)
local notation "T" => LocalFieldData.ofInstances F.Carrier
local notation "ρJ" => fun B : BlockShape (n + 1) => LocalFieldData.normalizedJacquet T B ρ

/-- Compact twisted traces vanish on Iwahori tests when the ambient fixed space is zero. -/
def KappaIwahoriCompactTraceVanishingStatement : Prop :=
  Continuous κ → IsKappaIntertwiner κ ρ A →
  Module.Finite (_root_.MonoidAlgebra ℂ G) ρ.asModule →
  (∀ k ∈ K, κ (determinant k) = 1) →
  fixedVectors ρ I = ⊥ →
  ∀ (μ : Measure G) [μ.IsHaarMeasure], μ (K : Set G) = 1 →
    ∀ f : SchwartzBruhat G, f ∈ Hecke.TestFunction.biInvariant I I →
      twistedDistribution μ ρ hρ A (SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen n) f) = 0

set_option maxHeartbeats 850000 in
theorem kappaIwahoriCompactTraceVanishing :
    KappaIwahoriCompactTraceVanishingStatement F ρ hρ κ A := by
  intro hκ hA hfg hκK hfix μ _ hμ f hf
  have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let AJ (B : BlockShape (n + 1)) := kappaNormalizedJacquetEnd B hA
  have hJ (B : BlockShape (n + 1)) : IsAdmissible (ρJ B) :=
    FiniteLengthAssembly.isAdmissible_normalizedJacquet F.canonicalTopologicalData B ρ hρ
  have hlen (B : BlockShape (n + 1)) :
      IsFiniteLength (_root_.MonoidAlgebra ℂ (B.Levi F.Carrier)) (ρJ B).asModule :=
    Parabolic.normalizedJacquetFiniteLength F.canonicalTopologicalData B ρ hρ hfg
  have hΘ (B : BlockShape (n + 1)) :
      ∃ Θ : B.Levi F.Carrier → ℂ, IsTwistedCharacterFunction (ρJ B) (hJ B) (AJ B) Θ := by
    obtain ⟨Θ, hΘ, _⟩ :=
      kappaLeviCharacterFiniteLength F.Carrier (n + 1) (Nat.succ_pos n) B κ
        (ρJ B) (hJ B) (hlen B) (AJ B)
        (kappaNormalizedJacquetEnd_covariance B hA (LocalFieldData.leviModulus T B))
    exact ⟨Θ, hΘ⟩
  choose Θ hΘ using hΘ
  rw [compactJacquetTraceFormula F ρ hρ κ hκ A hA hJ Θ hΘ hlen μ hμ f]
  refine (tsum_congr fun B => ?_).trans tsum_zero
  rw [kappaIwahoriObtuseTraceVanishing F B ρ κ hκ A hA hκK (hJ B)
    (standardIwahoriJacquet F.Carrier B ρ hρ.1 hfix) f hf, mul_zero]

end Langlands.BaseChange
