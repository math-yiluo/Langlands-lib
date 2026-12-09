import Langlands.Shimura.PEL.HarrisSmallSpectralInputs
import Langlands.Shimura.PEL.HarrisSmallMultiplicity
import Langlands.Shimura.PEL.HarrisKottwitzHilbertIntertwiner
import Langlands.Shimura.PEL.HarrisKottwitzSpectralRegrouping

/-!
# Spectral data on both Harris presentations

A representation on the small presentation can be compared with its pullback
to the original datum, with the same character conditions, traces and
automorphic multiplicity.
-/

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField KottwitzReal MeasureTheory _root_.Algebra

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} (S : HarrisSmallUnitaryData D)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ₀" => S.datum.rationalInvolution
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "C₀" => S.charts C

variable (Q : RealRepresentation S.datum (S.charts C))

/-- The bounded intertwiner for the double pullback restricts to the compact-finite parts. -/
noncomputable def smallRepresentation_largeRepresentation_finitePartEquiv :
    (S.smallRepresentation C (S.largeRepresentation C Q)).finitePart.toSubmodule ≃ₗ[ℂ]
      Q.finitePart.toSubmodule :=
  RealRepresentation.finitePartEquivOfIntertwiner
    (S.smallRepresentation_largeRepresentation_equiv C Q)
    (S.smallRepresentation_largeRepresentation_equiv_intertwines C Q)

theorem smallRepresentation_largeRepresentation_finitePartEquiv_compact
    (k : S.datum.archimedeanCentralizer C₀)
    (x : (S.smallRepresentation C (S.largeRepresentation C Q)).finitePart.toSubmodule) :
    S.smallRepresentation_largeRepresentation_finitePartEquiv C Q
        ((S.smallRepresentation C (S.largeRepresentation C Q)).compactAction k x) =
      Q.compactAction k (S.smallRepresentation_largeRepresentation_finitePartEquiv C Q x) :=
  RealRepresentation.finitePartEquivOfIntertwiner_compactAction
    (S.smallRepresentation_largeRepresentation_equiv C Q)
    (S.smallRepresentation_largeRepresentation_equiv_intertwines C Q) k x

theorem smallRepresentation_largeRepresentation_finitePartEquiv_lie
    (X : S.datum.complexLieAlgebra)
    (x : (S.smallRepresentation C (S.largeRepresentation C Q)).finitePart.toSubmodule) :
    S.smallRepresentation_largeRepresentation_finitePartEquiv C Q
        ((S.smallRepresentation C (S.largeRepresentation C Q)).lie X x) =
      Q.lie X (S.smallRepresentation_largeRepresentation_finitePartEquiv C Q x) :=
  RealRepresentation.finitePartEquivOfIntertwiner_lie
    (S.smallRepresentation_largeRepresentation_equiv C Q)
    (S.smallRepresentation_largeRepresentation_equiv_intertwines C Q) X x

theorem largeRepresentation_centralCharacter_iff (χ : Subgroup.center G →* ℂˣ) :
    HasCentralCharacter σ (S.largeRepresentation C Q).linearAction χ ↔
      HasCentralCharacter σ₀ Q.linearAction (S.smallCharacter χ) :=
  (S.smallRepresentation_centralCharacter_iff C (S.largeRepresentation C Q) χ).symm.trans
    ((S.smallRepresentation_largeRepresentation_isEquivalent C Q).hasCentralCharacter_iff _)

set_option maxHeartbeats 600000 in
theorem largeRepresentation_dualInfinitesimalCharacter_iff
    {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    {W : Type*} [AddCommGroup W] [Module L W]
    (ρ : ((σ).baseChange L).AlgebraicRepresentation W) :
    HasDualInfinitesimalCharacter D C ρ (S.largeRepresentation C Q) ↔
      HasDualInfinitesimalCharacter S.datum C₀ (S.smallCoefficient ρ) Q :=
  (S.smallRepresentation_dualInfinitesimalCharacter_iff ρ C
    (S.largeRepresentation C Q)).symm.trans
    ((S.smallRepresentation_largeRepresentation_isEquivalent C Q).hasDualInfinitesimalCharacter_iff _)

theorem largeRepresentation_hasTrace_iff {χ : Subgroup.center G →* ℂˣ}
    (f : TestFunction σ χ) (μ : Measure (normOne σ)) (c : ℂ) :
    (S.largeRepresentation C Q).HasTrace μ f.toFun c ↔
      Q.HasTrace (S.smallMeasure μ) (S.smallTest f).toFun c :=
  (S.smallRepresentation_hasTrace_iff C (S.largeRepresentation C Q) f μ c).symm.trans
    ((S.smallRepresentation_largeRepresentation_isEquivalent C Q).hasTrace_iff _ _ _)

theorem largeRepresentation_automorphicMultiplicity {U : Type*} [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ (σ).FiniteAdelicPoints U) :
    automorphicMultiplicity D C (S.largeRepresentation C Q) π =
      automorphicMultiplicity S.datum C₀ Q (S.smallFiniteRepresentation π) :=
  (S.automorphicMultiplicity_small C π (S.largeRepresentation C Q)).symm.trans
    (automorphicMultiplicity_eq_of_finitePartEquiv
      (S.smallRepresentation_largeRepresentation_finitePartEquiv C Q)
      (S.smallRepresentation_largeRepresentation_finitePartEquiv_compact C Q)
      (S.smallRepresentation_largeRepresentation_finitePartEquiv_lie C Q))

theorem largeRepresentation_infinitesimallyEquivalent_iff (P : RealRepresentation D C) :
    (S.largeRepresentation C Q).IsInfinitesimallyEquivalent P ↔
      Q.IsInfinitesimallyEquivalent (S.smallRepresentation C P) := by
  have hQ : (S.smallRepresentation C (S.largeRepresentation C Q)).IsInfinitesimallyEquivalent Q :=
    ⟨S.smallRepresentation_largeRepresentation_finitePartEquiv C Q,
      S.smallRepresentation_largeRepresentation_finitePartEquiv_compact C Q,
      S.smallRepresentation_largeRepresentation_finitePartEquiv_lie C Q⟩
  have ht := S.smallRepresentation_infinitesimallyEquivalent_iff C (S.largeRepresentation C Q) P
  exact ⟨fun h => hQ.symm.trans (ht.mpr h), fun h => ht.mp (hQ.trans h)⟩

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
