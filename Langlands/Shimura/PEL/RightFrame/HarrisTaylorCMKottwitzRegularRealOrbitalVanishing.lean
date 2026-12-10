import Langlands.BaseChange.RegularTransferMeasures
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Shimura.PEL.HarrisNonEllipticSingleClass
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar

/-! # Regular nonelliptic vanishing with compatible real quotient measures -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration Langlands.TraceFormula

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ

/-- Regular nonelliptic stable vanishing gives ordinary vanishing for the
quotient attached to any right-invariant centralizer Haar measure. -/
abbrev RegularRealOrbitalVanishingStatement : Prop :=
  ∀ (m : Measure G₁) [m.IsHaarMeasure] (f : G → ℂ),
    HasRegularNonEllipticVanishing D C m f →
    ∀ γ : G, IsRegularSemisimple D C γ → ¬ IsElliptic D C γ →
      ∀ (μ : Measure (sliceCentralizer D γ)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
        (ν : Measure (orbitalQuotient D γ)),
        IsCompatible (sliceCentralizer D γ) m μ ν →
          orbitalIntegral (normalized σ γ) ν (orbitalTest D γ f) = 0

theorem regularRealOrbitalVanishing : RegularRealOrbitalVanishingStatement D C := by
  intro m _ f hf γ hγ hne μ _ _ ν hν
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let Z := sliceCentralizer D γ
  have hZ := isClosed_sliceCentralizer D γ
  let : LocallyCompactSpace Z := hZ.locallyCompactSpace
  let : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology (Z : Set G₁)
  obtain ⟨O⟩ := nonempty_normalized_orbitalMeasures D C m γ (hγ.isSemisimple D C)
  let := O.haar
  let := O.rightInvariant
  let : O.centralizer.Regular := regular_of_haar_secondCountable O.centralizer
  obtain ⟨c, hc, hμ⟩ := exists_eq_smul_of_isMulRightInvariant O.centralizer μ
  have hscale := O.compatible.eq_smul_of_subgroup_smul hZ hν hμ
  have hzero := orbitalIntegral_eq_zero_of_isRegularSemisimple D C hf hγ hne zero_lt_one O
  rw [hscale, orbitalIntegral, twistedOrbitalIntegral_smul_measure] at hzero
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  exact (smul_eq_zero.mp hzero).resolve_left hc'

end Langlands.Shimura.KottwitzReal
