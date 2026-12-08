import Langlands.Shimura.PEL.HarrisKottwitzFixedLevelFiniteness
import Langlands.Shimura.PEL.HarrisKottwitzLevelColumnTrace
import Langlands.Shimura.PEL.HarrisKottwitzSpectralSupport
import Langlands.Shimura.PEL.HarrisKottwitzSummandProductTrace

/-! # The finite-level spectral support of a Harris test -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
open scoped CategoryTheory.MonObj InnerProductSpace TensorProduct NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 10000000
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
local notation "R" => canonicalL2BoundedRightAction
local notation "Q" => QuotientPoints s

local instance levelSpectralFiniteMeasurableSpace : MeasurableSpace Gf := borel _
local instance levelSpectralFiniteBorelSpace : BorelSpace Gf := ⟨rfl⟩

variable {hG : IsConnectedReductive D.rationalGroupScheme}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}

/-- The norm-one real centre acts on the summand by the prescribed character. -/
def HasNormOneSummandCharacter
    (hG : IsConnectedReductive G) (V : Submodule ℂ L₂) (χ : Z →* ℂˣ) : Prop :=
  ∀ (z : Z) (hz : z.val ∈ normOne s) (x : L₂), x ∈ V →
    D.harrisNormOneRightAction hG ⟨z.val, hz⟩ x = (χ z : ℂ) • x

omit [IsScalarTower E F A] in
set_option backward.isDefEq.respectTransparency false in
/-- A centrally covariant real test gives zero product operator on summands
whose norm-one central character fails the inverse character condition. -/
theorem harrisSummandProductOperator_eq_zero_of_not_hasNormOneSummandCharacter
    [SecondCountableTopology Gf] (hD : D.IsDivision) (K : CompactOpenLevel Gf) {χ : Z →* ℂˣ}
    (mr : Measure G₁) [mr.IsHaarMeasure] (f : TestFunction s χ) (hf : IsCentrallyCovariant D f)
    (mf : Measure Gf) [mf.IsHaarMeasure] (a : LevelHeckeAlgebra ℂ K.subgroup)
    {c : ℝ≥0}
    (hm : (Measure.map (fun x : G₁ × Gf => (x : Q)) (mr.prod mf) : Measure Q) =
      c • D.normOneQuotientPointsHaar hD hG)
    (hV : IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ G centralSplitTorusCharacter hG) V)
    (hZ : ¬ D.HasNormOneSummandCharacter hG V χ⁻¹) :
    D.harrisSummandProductOperator (hG := hG) K mr f mf a hV.1 hV.2.2.1 = 0 := by
  let : CompleteSpace V := hV.1.completeSpace_coe
  obtain ⟨ψ, hψ, havg, hcov⟩ :=
    D.exists_adelicTestFunction_canonicalNormOneAverage_covariance hD hG f (toSchwartzBruhat K a)
  have hψI : Integrable ψ (Measure.haar : Measure Ga) :=
    hψ.1.1.integrable_of_hasCompactSupport hψ.2.1
  rw [D.harrisSummandProductOperator_eq_compression hD K mr f mf a hm ψ hψI havg
    hV.1 hV.2.2.1]
  by_contra hnonzero
  have hNZ : ∃ x ∈ V, canonicalIntegratedAction ℚ G hG ψ hψI x ≠ 0 := by
    by_contra! h
    apply hnonzero
    have hcomp : summandCompression V (canonicalIntegratedAction ℚ G hG ψ hψI) = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      simp [summandCompression, h x.val x.property]
    rw [hcomp]
    change (c : ℂ) • (0 : V →L[ℂ] V) = (0 : V →L[ℂ] V)
    apply ContinuousLinearMap.ext
    intro x
    simp
  apply hZ
  intro z hz x hx
  let z' : ↥(Z ⊓ normOne s) := ⟨z.val, z.property, hz⟩
  have h :=
    D.canonicalSummand_inverseCentralCharacter hG ψ hψI χ (hcov hf) V hV hNZ z' x hx
  let g := ofInfinite ℚ G (D.infiniteAdelicPointsContinuousEquiv.symm z.val)
  have hg : g = D.adelicPointsContinuousEquiv.symm (z'.val, 1) := by
    apply D.adelicPointsContinuousEquiv.injective
    dsimp only [g]
    rw [D.adelicPointsContinuousEquiv_ofInfinite, ContinuousMulEquiv.apply_symm_apply,
      ContinuousMulEquiv.apply_symm_apply]
  change R hG g x = ((χ z)⁻¹ : ℂˣ) • x
  rw [hg]
  exact h

section RealFactor

variable {d N : ℕ} {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {J : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V}
  (T : D.AutomorphicTensorFactors C J.toForms)

/-- At nonzero level the inverse central character extends the real column
to the full real action and supplies a fixed vector in the canonical summand. -/
theorem AutomorphicTensorFactors.exists_levelRealRepresentation
    [SecondCountableTopology Gf] [CompactSpace (CanonicalQuotient ℚ G)]
    (hD : D.IsDivision) (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (K : CompactOpenLevel Gf) (χ : Z →* ℂˣ) (hχ : Continuous χ)
    (mf : Measure Gf) [mf.IsHaarMeasure] [mf.IsMulRightInvariant]
    (hmf : mf (K.subgroup : Set Gf) = 1)
    (hK₀ : IsCompact (K₀ : Set Ga))
    (hKinf : K₀.comap (ofInfinite ℚ G).toMonoidHom = D.infiniteArchimedeanCompact C)
    (hV : IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ G centralSplitTorusCharacter hG) V)
    (hZ : D.HasNormOneSummandCharacter hG V χ⁻¹)
    (q : fixedVectors (twist (finiteScaleTwistCharacter s χ)⁻¹ T.finiteAction) K.subgroup)
    (hq : q ≠ 0) :
    let M := T.hilbertColumn D C q.val
    let Kf := K.subgroup.comap D.finiteAdelicPointsContinuousEquiv.toMonoidHom
    ∃ (P : RealRepresentation.{0, 0, 0, 0} D C) (i : P.Space ≃ₗᵢ[ℂ] M) (c : ℂ),
      M ≤ V ∧ (∀ (g : G₁) x, (i (P.action g.val x)).val =
        D.harrisNormOneRightAction hG g (i x).val) ∧
      P.IsUnitaryOnNormOne ∧ HasCentralCharacter s P.linearAction χ⁻¹ ∧
      (∃ x ∈ V, x ≠ 0 ∧ ∀ b ∈ Kf,
        canonicalL2RightAction ℚ G centralSplitTorusCharacter hG (ofFinite ℚ G b) x = x) ∧
      (∀ t : ℝ, (χ⁻¹ (scalarCentral s (positiveRealScalarExp t).val) : ℂ) =
        Complex.exp (c * (t : ℂ))) ∧
      ∃ e : T.archimedean ≃ₗ[ℂ] P.finitePart.toSubmodule,
        (∀ u, (i (e u).val : L₂) = T.archimedeanHilbertSlice q.val u) ∧
        (∀ k u, e ((χ⁻¹ (scalarCentral s (harrisCompactScalar D C k).val) : ℂ) •
          T.compactAction k u) = P.compactAction k (e u)) ∧
        ∀ X u, e (T.lieAction X u + D.adelicScaleLieCharacter C c X • u) = P.lie X (e u) := by
  let M := T.hilbertColumn D C q.val
  let Kf := K.subgroup.comap D.finiteAdelicPointsContinuousEquiv.toMonoidHom
  let L : OpenSubgroup (FiniteAdelicGroupPoints ℚ G) :=
    ⟨Kf, K.openSubgroup.isOpen.preimage D.finiteAdelicPointsContinuousEquiv.continuous⟩
  obtain ⟨hMV, hMr, hMf, hMfin⟩ :=
    T.hilbertColumn_properties D C K χ q hq mf hmf hK₀ hV.1 hV.2.2.1
  have hfix (x : L₂) (hx : x ∈ M) (b : FiniteAdelicGroupPoints ℚ G) (hb : b ∈ Kf) :
      canonicalL2RightAction ℚ G centralSplitTorusCharacter hG (ofFinite ℚ G b) x = x := by
    have h := hMf ⟨D.finiteAdelicPointsContinuousEquiv b, hb⟩ x hx
    change R hG
      (ofFinite ℚ G (D.finiteAdelicPointsContinuousEquiv.symm (D.finiteAdelicPointsContinuousEquiv b)))
      x = x at h
    rwa [ContinuousMulEquiv.symm_apply_apply] at h
  have hMs : M ≤ Langlands.smoothVectors
      ((canonicalL2RightAction ℚ G centralSplitTorusCharacter hG).comp
        (ofFinite ℚ G).toMonoidHom) := by
    intro x hx
    exact ⟨L, fun b => hfix x hx b.val b.property⟩
  obtain ⟨c, hc⟩ := D.exists_scaleCharacterExponent χ⁻¹ hχ.inv
  obtain ⟨P, i, hi, hPu, hPc, e, he, heK, heL⟩ :=
    T.exists_columnRealRepresentation D C hD hr hKinf q.val
      (fun h => hq (Subtype.ext h)) hMr hMs hMfin χ⁻¹ c hχ.inv hc
  have hPc' : HasCentralCharacter s P.linearAction χ⁻¹ :=
    hPc (fun z hz x => Subtype.ext (hZ z hz x.val (hMV x.property)))
  let : Nontrivial P.Space := P.irreducible.1
  obtain ⟨x, hx⟩ := exists_ne (0 : P.Space)
  have hw : (i x).val ≠ 0 := fun h =>
    hx (i.injective (by simpa only [map_zero] using (Subtype.ext h : i x = 0)))
  refine ⟨P, i, c, hMV, fun g x => congrArg Subtype.val (hi g x), hPu, hPc', ?_,
    hc, e, he, heK, heL⟩
  exact ⟨(i x).val, hMV (i x).property, hw, hfix _ (i x).property⟩

end RealFactor

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- One representation with the dual infinitesimal character supplies the
common scalar function for all representations with that character. -/
theorem exists_common_dualInfinitesimalCharacterScalars
    {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    {W : Type*} [AddCommGroup W] [Module L W]
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
    [Nontrivial (Module.Dual ℂ (ℂ ⊗[L] W))]
    (P : RealRepresentation.{0, 0, 0, 0} D C) (hP : HasDualInfinitesimalCharacter D C ρ P) :
    ∃ κ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra) → ℂ,
      ∀ P' : RealRepresentation.{0, 0, 0, 0} D C, HasDualInfinitesimalCharacter D C ρ P' →
        ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra),
          UniversalEnvelopingAlgebra.lift ℂ P'.lie z = κ z • 1 := by
  classical
  choose κ hκ _ using hP
  refine ⟨κ, fun P' hQ z => ?_⟩
  obtain ⟨c, hc, hQz⟩ := hQ z
  obtain ⟨x, hx⟩ := exists_ne (0 : Module.Dual ℂ (ℂ ⊗[L] W))
  have he : c • x = κ z • x := by
    simpa using LinearMap.congr_fun (hc.symm.trans (hκ z)) x
  rw [← smul_left_injective ℂ hx he]
  exact hQz

end Langlands.Shimura.CentralSimpleUnitaryData
