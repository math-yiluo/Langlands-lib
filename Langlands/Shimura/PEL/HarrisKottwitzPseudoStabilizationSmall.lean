import Langlands.Algebra.CentralSimple.NumberFieldUnitaryConjugateRepresentativesProof
import Langlands.Shimura.PEL.HarrisKottwitzInfinitesimalClassTrace
import Langlands.Shimura.PEL.HarrisKottwitzPseudoStabilizationReduction
import Langlands.Shimura.Unitary.SimilitudeCohomologicalRationalityProof

/-! # Harris trace comparison for small realizations -/

noncomputable section

open MeasureTheory NumberField Langlands.GroupScheme Langlands.Global
  Langlands.Global.RestrictionSplitCentre Langlands.CentralSimple

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

namespace Langlands.Shimura.KottwitzReal

open KottwitzGlobal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type*} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "Gf" => (σ).FiniteAdelicPoints

local instance finiteMeasurableSpace : MeasurableSpace Gf := borel _
local instance finiteBorelSpace : BorelSpace Gf := ⟨rfl⟩

/-- The centrally covariant comparison for small division data and real Hilbert spaces, given
inner-twist covolume invariance and finite congruence-volume order independence. -/
theorem harrisKottwitzCentrallyCovariantComparison_small
    (hcovol : UnitarySimilitudeInnerTwistCovolumeStatement)
    (horders : SimilitudeCongruenceVolumeOrderIndependenceStatement) :
    HarrisKottwitzCentrallyCovariantComparison.{0, 0, 0, _, 0} D C ρ := by
  intro hD hr hρ χ hχ μ hμ _ U _ _ π hπa hπi f₁ f₂ hf₁ hf₂ hstable hvan r P hsep hP
    hcover t₁ t₂ ht₁ ht₂
  classical
  let : Module.Finite ℚ A := D.finite_rat
  let hG := D.rationalGroupScheme_isConnectedReductive C
  let : CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme) :=
    (D.compactCanonicalRationalQuotients C hD).2
  let : SecondCountableTopology D.rationalInvolution.FiniteAdelicPoints :=
    D.secondCountableTopology_finiteAdelicPoints hD hG
  let : μ.IsHaarMeasure := hμ
  let : Nontrivial U := by
    have := (Representation.irreducible_iff_isSimpleModule_asModule π).mp hπi
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ D.rationalInvolution.FiniteAdelicPoints) π.asModule
  have hχc := continuous_coefficientCharacter D ρ hρ χ hχ
  obtain ⟨K, hfix⟩ := D.exists_compactOpenLevel_fixedVectors_ne_bot π hπa.1
  obtain ⟨mf, c, hmf, hmfR, hK, hc, hm⟩ :=
    D.exists_biinvariant_normOneQuotientPointsProductHaar hD hG μ K
  let : mf.IsHaarMeasure := hmf
  let : mf.IsMulRightInvariant := hmfR
  obtain ⟨S⟩ := D.exists_harrisHilbertSpectrum C hD hr hG
  let column (i : S.levelCharacterIndices χ K) : S.LevelColumn χ K i.val :=
    Classical.choice (S.exists_levelColumn hD hr χ hχc K mf hK i)
  let : Finite (S.dualLevelIndices ρ column) := S.finite_dualLevelIndices ρ column hD hr inferInstance hρ
  let : Fintype (S.dualLevelIndices ρ column) := Fintype.ofFinite _
  let : Fintype (S.finiteTypeIndices ρ column π) := Fintype.ofFinite _
  obtain ⟨tr₁, tr₂, htr, heq⟩ := S.exists_traces_sum_eq_finiteTypeIndices ρ column π hcovol horders
    numberFieldUnitaryConjugateRepresentatives hD hr μ mf hK hc hm hπa hπi hfix f₁ f₂ hf₁ hf₂
    hstable hvan
  have h₁ := S.sum_finiteTypeIndices_trace_eq_sum_automorphicMultiplicity_mul_trace ρ column π
    hD hr hχc hπa hπi hfix P hsep hP hcover (fun Q hQ hd => (hvan Q hQ hd).1)
    tr₁ t₁ (fun i => (htr i).1) ht₁
  have h₂ := S.sum_finiteTypeIndices_trace_eq_sum_automorphicMultiplicity_mul_trace ρ column π
    hD hr hχc hπa hπi hfix P hsep hP hcover (fun Q hQ hd => (hvan Q hQ hd).2)
    tr₂ t₂ (fun i => (htr i).2) ht₂
  exact h₁.symm.trans (heq.trans h₂)

/-- Kottwitz's real trace comparison for small division data and real Hilbert spaces, given
inner-twist covolume invariance and finite congruence-volume order independence. -/
theorem harrisKottwitzPseudoStabilization_small
    (hcovol : UnitarySimilitudeInnerTwistCovolumeStatement)
    (horders : SimilitudeCongruenceVolumeOrderIndependenceStatement) :
    HarrisKottwitzPseudoStabilizationStatement.{0, 0, 0, _, 0} D C ρ :=
  HarrisKottwitzPseudoStabilizationStatement.of_centrallyCovariant D C ρ
    (harrisKottwitzCentrallyCovariantComparison_small D C ρ hcovol horders)

end Langlands.Shimura.KottwitzReal
