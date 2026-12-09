import Langlands.BaseChange.CompactJacquetAlternatingTrace
import Langlands.BaseChange.CompactJacquetOneBlockTrace

/-! # The determinant-twisted compact Jacquet trace formula -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Correspondence GeneralLinear Geometric HarmonicAnalysis JacquetLanglands MeasureTheory
  TwistedVanDijk Unramified

universe u uV

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V) (hρ : IsAdmissible ρ)
  (κ : F.Carrierˣ →* Circle) (hκ : Continuous κ)
  (A : Module.End ℂ V) (hA : IsKappaIntertwiner κ ρ A)

local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "T" => LocalFieldData.ofInstances F.Carrier
local notation "ρJ" => fun B : BlockShape (n + 1) => LocalFieldData.normalizedJacquet T B ρ
local notation "AJ" => fun B : BlockShape (n + 1) => kappaNormalizedJacquetEnd B hA
local notation "fJ" => fun B : BlockShape (n + 1) => kappaParabolicConstantTerm F.Carrier B κ hκ

/-- The determinant-twisted trace on the single-slope cutoff is the alternating
sum of normalized Jacquet traces on the obtuse cutoffs of the weighted constant terms. -/
def CompactJacquetTraceFormulaStatement : Prop :=
  ∀ (hJ : ∀ B, IsAdmissible (ρJ B))
    (Θ : ∀ B : BlockShape (n + 1), B.Levi F.Carrier → ℂ),
    (∀ B, IsTwistedCharacterFunction (ρJ B) (hJ B) (AJ B) (Θ B)) →
    (∀ B : BlockShape (n + 1), IsFiniteLength (_root_.MonoidAlgebra ℂ (B.Levi F.Carrier))
      (ρJ B).asModule) →
    ∀ (μ : Measure G) [μ.IsHaarMeasure],
      μ (standardMaximalCompact F.Carrier (n + 1) : Set G) = 1 →
      ∀ f : SchwartzBruhat G,
        twistedDistribution μ ρ hρ A (SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen n) f) =
          ∑' B : BlockShape (n + 1), (-1 : ℂ) ^ B.cuts.card *
            twistedDistribution (orbitalDescentLeviHaar F.Carrier B) (ρJ B) (hJ B) (AJ B)
              (SchwartzBruhat.cutoff (isClopen_compactJacquetObtuseSet B) (fJ B f))

theorem compactJacquetTraceFormula : CompactJacquetTraceFormulaStatement F ρ hρ κ hκ A hA := by
  intro hJ Θ hΘ hlen μ _ hμ f
  let C := (BlockShape.cutEquiv (n + 1)).symm ∅
  have hC : C.length = 1 := by
    have hcuts : C.cuts = ∅ := BlockShape.cuts_cutEquiv_symm ∅
    have hcard := C.cuts_card
    rw [hcuts, Finset.card_empty] at hcard
    have hpos := C.toComposition.length_pos_iff.mpr (Nat.succ_pos n)
    have hlength : C.toComposition.length = C.length := by
      simp only [BlockShape.toComposition, Composition.length, List.length_ofFn]
    omega
  rw [compactJacquetAlternatingTrace F ρ κ hκ A hA hJ Θ hΘ hlen f]
  exact (compactJacquetOneBlockTrace F C κ hκ ρ hρ A hA hC (hJ C) (Θ C) (hΘ C) μ hμ f).symm

end Langlands.BaseChange
