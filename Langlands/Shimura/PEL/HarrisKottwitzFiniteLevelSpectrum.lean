import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientEligibleType
import Langlands.Shimura.PEL.HarrisKottwitzLevelSpectralSupport
import Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace
import Langlands.Shimura.Unitary.SimilitudeArchimedeanMaximalCompact
import Langlands.TraceFormula.CanonicalCompactL2Decomposition

/-! # The finite spectral expansion of a Harris trace -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
open scoped CategoryTheory.MonObj InnerProductSpace TensorProduct NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.Archimedean Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.TraceFormula
  Langlands.HarishChandraSchwartz LevelHecke

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Ga" => AdelicGroupPoints ℚ G
local notation "Gf" => (s).FiniteAdelicPoints
local notation "G₁" => normOne s
local notation "Z" => Subgroup.center ((s).Points ℝ)
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)
local notation "Q" => QuotientPoints s

local instance spectrumFiniteMeasurableSpace : MeasurableSpace Gf := borel _
local instance spectrumFiniteBorelSpace : BorelSpace Gf := ⟨rfl⟩

/-- An irreducible Hilbert decomposition with tensor realizations of the finite vectors. -/
structure HarrisHilbertSpectrum (hG : IsConnectedReductive G) where
  maximalCompact : Subgroup Ga
  isMaximalCompact : IsMaximalCompactSubgroup ℚ G maximalCompact
  compactAtInfinity : maximalCompact.comap (ofInfinite ℚ G).toMonoidHom =
    D.infiniteArchimedeanCompact C
  matrixDim : ℕ
  matrix : MatrixRepresentation G (Fin matrixDim)
  matrixDim_pos : 0 < matrixDim
  matrix_closed : IsClosedSubgroup matrix
  smoothDim : ℕ
  smooth : SmoothOfRelativeDimension smoothDim (G).X.hom
  Index : Type
  summand : Index → Submodule ℂ L₂
  irreducible : ∀ i, IsIrreducibleSubrepresentation
    (canonicalL2RightAction ℚ G centralSplitTorusCharacter hG) (summand i)
  hilbertSum : IsHilbertSum ℂ (fun i => summand i) (fun i => (summand i).subtypeₗᵢ)
  forms : ∀ i, D.JointAutomorphicFormsRealization C hG maximalCompact matrix smooth (summand i)
  tensor : ∀ i, D.AutomorphicTensorFactors C (forms i).toForms

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
private theorem spectrum_matrixDim_pos {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hρ : IsClosedSubgroup rho) : 0 < N := by
  by_contra! h
  have hN : N = 0 := by omega
  subst N
  let : IsClosedImmersion rho.hom.hom.left := hρ
  let : Mono rho.hom.hom := Over.mono_of_mono_left _
  let e := D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℝ)
  let a := D.realScalar 2 (by norm_num)
  have ha : e.symm a = e.symm 1 := rho.pointMatrix_injective _ (Subsingleton.elim _ _)
  have he : a = 1 := e.symm.injective ha
  have hν := congrArg (fun x : (s).Points ℝ =>
    ((((s).baseChange ℝ).multiplier x : ℝˣ) : ℝ)) he
  change (2 : ℝ) ^ 2 = 1 at hν
  norm_num at hν

omit [Module.Finite ℚ A] in
/-- The compact quotient supplies a Hilbert spectrum adapted to the Harris compact group. -/
theorem exists_harrisHilbertSpectrum (hD : D.IsDivision) (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (hG : IsConnectedReductive G) : Nonempty (D.HarrisHilbertSpectrum C hG) := by
  classical
  let hX := (D.compactCanonicalRationalQuotients C hD).2
  obtain ⟨V, hV, hsum, _⟩ := canonicalCompactL2Decomposition hG hX
  obtain ⟨K₀, hK₀, hK₀inf⟩ := D.exists_maximalCompact_archimedeanCompact C hr
  obtain ⟨d, hsmooth⟩ := hG.exists_smoothOfRelativeDimension
  let : Smooth (G).X.hom := hG.smooth
  obtain ⟨N, rho, hρ⟩ := affineLinearEmbeddingStatement ℚ G hG.isAffineHom inferInstance
  have hN := spectrum_matrixDim_pos D rho hρ
  have hirr (i : V) : IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ G centralSplitTorusCharacter hG) i.val :=
    ⟨(hV i.val i.property).2.1, (hV i.val i.property).1, (hV i.val i.property).2.2⟩
  let J (i : V) := Classical.choice (D.exists_jointAutomorphicFormsRealization C hD hr hG K₀
    hK₀ hK₀inf rho hN hρ hsmooth i.val (hirr i))
  exact ⟨⟨K₀, hK₀, hK₀inf, N, rho, hN, hρ, d, hsmooth, V, Subtype.val, hirr, hsum, J,
    fun i => Classical.choice ((J i).exists_tensorFactors D C)⟩⟩

namespace HarrisHilbertSpectrum

variable {D C} {hG : IsConnectedReductive D.rationalGroupScheme}
  (S : D.HarrisHilbertSpectrum C hG)

/-- The finite tensor action with the scale twist used by the Harris test. -/
def finiteAction (χ : Z →* ℂˣ) (i : S.Index) :
    Representation ℂ Gf (S.tensor i).finite :=
  twist (finiteScaleTwistCharacter s χ)⁻¹ (S.tensor i).finiteAction

/-- The fixed vectors of the twisted finite action at the prescribed level. -/
abbrev level (χ : Z →* ℂˣ) (K : CompactOpenLevel Gf) (i : S.Index) :=
  fixedVectors (S.finiteAction χ i) K.subgroup

/-- The spectral indices with the inverse norm-one central character and nonzero level. -/
def levelCharacterIndices (χ : Z →* ℂˣ) (K : CompactOpenLevel Gf) : Set S.Index :=
  {i | D.HasNormOneSummandCharacter hG (S.summand i) χ⁻¹ ∧ S.level χ K i ≠ ⊥}

/-- A realized real factor at a nonzero finite-level vector of an eligible summand. -/
structure LevelColumn (χ : Z →* ℂˣ) (K : CompactOpenLevel Gf) (i : S.Index) where
  vector : S.level χ K i
  vector_ne_zero : vector ≠ 0
  real : RealRepresentation.{0, 0, 0, 0} D C
  isometry : real.Space ≃ₗᵢ[ℂ] (S.tensor i).hilbertColumn D C vector.val
  column_le : (S.tensor i).hilbertColumn D C vector.val ≤ S.summand i
  action_eq : ∀ (g : G₁) x, (isometry (real.action g.val x)).val =
    D.harrisNormOneRightAction hG g (isometry x).val
  unitary : real.IsUnitaryOnNormOne
  character : HasCentralCharacter s real.linearAction χ⁻¹
  hasFixed : ∃ x ∈ S.summand i, x ≠ 0 ∧
    ∀ b ∈ K.subgroup.comap D.finiteAdelicPointsContinuousEquiv.toMonoidHom,
      canonicalL2RightAction ℚ G centralSplitTorusCharacter hG (ofFinite ℚ G b) x = x
  exponent : ℂ
  character_exp : ∀ t : ℝ, (χ⁻¹ (scalarCentral s (positiveRealScalarExp t).val) : ℂ) =
    Complex.exp (exponent * (t : ℂ))
  finiteEquiv : (S.tensor i).archimedean ≃ₗ[ℂ] real.finitePart.toSubmodule
  finiteEquiv_apply : ∀ u, (isometry (finiteEquiv u).val : L₂) =
    (S.tensor i).archimedeanHilbertSlice vector.val u
  compact_eq : ∀ k u, finiteEquiv ((χ⁻¹ (scalarCentral s (harrisCompactScalar D C k).val) : ℂ) •
    (S.tensor i).compactAction k u) = real.compactAction k (finiteEquiv u)
  lie_eq : ∀ X u, finiteEquiv ((S.tensor i).lieAction X u +
    D.adelicScaleLieCharacter C exponent X • u) = real.lie X (finiteEquiv u)

/-- Real columns exist for all indices with the prescribed character and nonzero level. -/
theorem exists_levelColumn
    [SecondCountableTopology Gf] [CompactSpace (CanonicalQuotient ℚ G)]
    (hD : D.IsDivision) (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (χ : Z →* ℂˣ) (hχ : Continuous χ) (K : CompactOpenLevel Gf)
    (mf : Measure Gf) [mf.IsHaarMeasure] [mf.IsMulRightInvariant]
    (hmf : mf (K.subgroup : Set Gf) = 1) (i : S.levelCharacterIndices χ K) :
    Nonempty (S.LevelColumn χ K i.val) := by
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot i.property.2
  let q : S.level χ K i.val := ⟨v, hv⟩
  have hq : q ≠ 0 := fun h => hne (congrArg Subtype.val h)
  obtain ⟨P, a, c, hle, ha, hu, hc, hfix, he, e, happly, hK, hL⟩ :=
    (S.tensor i.val).exists_levelRealRepresentation D C hD hr K χ hχ mf hmf
      S.isMaximalCompact.1 S.compactAtInfinity (S.irreducible i.val) i.property.1 q hq
  exact ⟨⟨q, hq, P, a, hle, ha, hu, hc, hfix, c, he, e, happly, hK, hL⟩⟩

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type*} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
  {K : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints}
  (column : ∀ i : S.levelCharacterIndices χ K, S.LevelColumn χ K i.val)

/-- The real columns at this level having the dual infinitesimal character. -/
def dualLevelIndices : Set (S.levelCharacterIndices χ K) :=
  {i | HasDualInfinitesimalCharacter D C ρ (column i).real}

omit [Module.Finite ℚ A] in
/-- The dual infinitesimal character restricts the level spectrum to finitely many indices. -/
theorem finite_dualLevelIndices [FiniteDimensional L W]
    (hD : D.IsDivision) (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (hX : CompactSpace (CanonicalQuotient ℚ G)) (hρ : IsIrreducibleCoefficient D ρ) :
    Finite (S.dualLevelIndices ρ column) := by
  classical
  let : Nontrivial (Module.Dual ℂ (ℂ ⊗[L] W)) :=
    nontrivial_coefficientDual_of_isIrreducibleCoefficient D ρ hρ
  by_cases h : Nonempty (S.dualLevelIndices ρ column)
  · let i₀ := Classical.choice h
    obtain ⟨κ, hκ⟩ :=
      D.exists_common_dualInfinitesimalCharacterScalars C ρ (column i₀.val).real i₀.property
    let idx (i : S.dualLevelIndices ρ column) : S.Index := i.val.val
    have hinj : Function.Injective idx := Subtype.val_injective.comp Subtype.val_injective
    let Kf := K.subgroup.comap D.finiteAdelicPointsContinuousEquiv.toMonoidHom
    have hKf : IsOpen (Kf : Set (FiniteAdelicGroupPoints ℚ G)) :=
      K.openSubgroup.isOpen.preimage D.finiteAdelicPointsContinuousEquiv.continuous
    refine D.finite_harrisSummands_of_fixedLevel_of_infinitesimalCharacter C hD hr hG hX
      Kf hKf (S.summand ∘ idx) (fun i => S.irreducible (idx i)) (S.hilbertSum.OrthogonalFamily.comp hinj)
      (fun i => (column i.val).real) χ⁻¹ κ
      (fun i => (column i.val).unitary) (fun i => (column i.val).character)
      (fun i => hκ _ i.property) (fun i => (column i.val).hasFixed) ?_
    intro i
    let col := column i.val
    refine ⟨((S.tensor (idx i)).hilbertColumn D C col.vector.val).subtypeₗᵢ.comp
      col.isometry.toLinearIsometry, fun x => col.column_le (col.isometry x).property, col.action_eq⟩
  · have : IsEmpty (S.dualLevelIndices ρ column) := not_nonempty_iff.mp h
    infer_instance

/-- The adelic trace with the product Haar normalization is the finite sum of
real column traces times their finite level Hecke traces. -/
theorem trace_eq_sum_dualLevelIndices
    [SecondCountableTopology Gf] [Fintype (S.dualLevelIndices ρ column)]
    (hD : D.IsDivision) (mr : Measure G₁) [mr.IsHaarMeasure]
    (mf : Measure Gf) [mf.IsHaarMeasure] [mf.IsMulRightInvariant]
    (hmf : mf (K.subgroup : Set Gf) = 1) {c : ℝ≥0}
    (hm : (Measure.map (fun x : G₁ × Gf => (x : Q)) (mr.prod mf) : Measure Q) =
      c • D.normOneQuotientPointsHaar hD hG)
    (f : TestFunction s χ) (hf : IsCentrallyCovariant D f)
    (hvan : ∀ P : RealRepresentation.{0, 0, 0, 0} D C, HasCentralCharacter s P.linearAction χ⁻¹ →
      ¬ HasDualInfinitesimalCharacter D C ρ P → P.HasTrace mr f.toFun 0) :
    ∃ tr : S.dualLevelIndices ρ column → ℂ,
      (∀ i, (column i.val).real.HasTrace mr f.toFun (tr i)) ∧
      ∀ (a : LevelHeckeAlgebra ℂ K.subgroup)
        (ψ : Ga → ℂ) (hψI : Integrable ψ (Measure.haar : Measure Ga)),
        IsAdelicTestFunction ℚ G ψ →
        (∀ z : normOneSubgroup ℚ G,
          let y := D.normOneAdelicPointsContinuousEquiv hD hG z
          canonicalNormOneAverage ℚ G hG ψ z = f.toFun y.1.val *
            finiteWeightedTest s χ (toSchwartzBruhat K a) y.2) →
        (c : ℂ) * operatorTrace (canonicalIntegratedAction ℚ G hG ψ hψI) =
          ∑ i : S.dualLevelIndices ρ column,
            LinearMap.trace ℂ (S.level χ K i.val.val) (Algebra.lsmul ℂ ℂ _ a) * tr i := by
  classical
  let (i : S.Index) : CompleteSpace (S.summand i) := (S.irreducible i).1.completeSpace_coe
  let O (a : LevelHeckeAlgebra ℂ K.subgroup) (i : S.Index) :=
    D.harrisSummandProductOperator (hG := hG) K mr f mf a
      (S.irreducible i).1 (S.irreducible i).2.2.1
  have hTr (i : S.Index) (a : LevelHeckeAlgebra ℂ K.subgroup) : IsTraceClass (O a i) :=
    D.harrisSummandProductOperator_isTraceClass hD K mr f mf a hm
      (S.irreducible i).1 (S.irreducible i).2.2.1
  have hfactor (i : S.levelCharacterIndices χ K) :=
    (S.tensor i.val).summandTrace_factorization D C K χ mf hmf S.isMaximalCompact.1
      (S.irreducible i.val).1 (S.irreducible i.val).2.2.1 mr f (hTr i.val)
      (column i).vector (column i).vector_ne_zero (column i).column_le
      (column i).real (column i).isometry (column i).action_eq
  choose t ht hfac using hfactor
  refine ⟨fun i => t i.val, fun i => ht i.val, fun a ψ hψI hψ havg => ?_⟩
  have hsum : HasSum (fun i => operatorTrace (O a i))
      ((c : ℂ) * operatorTrace (canonicalIntegratedAction ℚ G hG ψ hψI)) :=
    D.harrisSummandProductOperator_trace_hasSum hD K mr f mf a hm ψ hψI havg hψ S.summand
      (fun i => (S.irreducible i).1) (fun i => (S.irreducible i).2.2.1) S.hilbertSum
  have hcentral : Function.support (fun i => operatorTrace (O a i)) ⊆ S.levelCharacterIndices χ K := by
    intro i hi
    by_contra h
    apply hi
    change ¬ (D.HasNormOneSummandCharacter hG (S.summand i) χ⁻¹ ∧ S.level χ K i ≠ ⊥) at h
    have hzero : O a i = 0 := by
      by_cases hz : D.HasNormOneSummandCharacter hG (S.summand i) χ⁻¹
      · have hU : S.level χ K i = ⊥ := by simpa only [hz, true_and, not_not] using h
        have hB := (S.tensor i).summandLevelOperator_eq_zero D C K χ mf
          S.isMaximalCompact.1 (S.irreducible i).1 (S.irreducible i).2.2.1 hU a
        simp only [O, harrisSummandProductOperator, hB, mul_zero]
      · exact D.harrisSummandProductOperator_eq_zero_of_not_hasNormOneSummandCharacter
          hD K mr f hf mf a hm (S.irreducible i) hz
    change operatorTrace (O a i) = 0
    rw [hzero, operatorTrace_zero]
  have hsum₁ := (hasSum_subtype_iff_of_support_subset hcentral).mpr hsum
  have hdual : Function.support (fun i : S.levelCharacterIndices χ K =>
      operatorTrace (O a i.val)) ⊆ S.dualLevelIndices ρ column := by
    intro i hi
    by_contra h
    apply hi
    have hz := RealRepresentation.hasTrace_unique (ht i) (hvan _ (column i).character h)
    change operatorTrace (O a i.val) = 0
    rw [show operatorTrace (O a i.val) = _ from hfac i a, hz, mul_zero]
  have hsum₂ := (hasSum_subtype_iff_of_support_subset hdual).mpr hsum₁
  have he := hsum₂.unique (hasSum_fintype _)
  rw [he]
  exact Finset.sum_congr rfl fun i _ => hfac i.val a

end HarrisHilbertSpectrum

end Langlands.Shimura.CentralSimpleUnitaryData
