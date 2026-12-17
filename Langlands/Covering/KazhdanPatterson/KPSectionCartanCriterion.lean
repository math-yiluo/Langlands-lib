import Langlands.Covering.KazhdanPatterson.KPSectionPowerCriterion
import Langlands.Covering.KazhdanPatterson.KPSectionPlaceFamily
import Langlands.Covering.KazhdanPatterson.KPSectionOrbitalReduction
import Langlands.Covering.KazhdanPatterson.KPCompletionWithRoots
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanCases

/-! # Spherical orbital transfer from spectral replacement at one finite place -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4500
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson
open Conductor GeneralLinear GeneralLinear.Iwasawa JacquetLanglands BaseChange Global
open NormalizedTwoCocycle.Extension (projection)
open KTheory CharZeroLocalField Unramified Correspondence Hecke.TestFunction KPArchRadial
open _root_.MeasureTheory NumberField IsDedekindDomain
open scoped Classical NNReal
open private coprime_residueChar_of_abs_eq_one from Langlands.Covering.KazhdanPatterson.KPIntegralJordanCases
attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

/-- The scalar roots of unity lie in the left stabilizer of the compact
ordinary Cartan test. -/
theorem kpSectionLinearCartanTest_scalar {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)
    {r n : ℕ} [NeZero n] (ϖ : E.Carrierˣ) (b : SphericalDominantExponents r)
    (a : E.Carrierˣ) (ha : a ^ n = 1) (g : GeneralLinear (r+1) E.Carrier) :
    kpSectionLinearCartanTest E ϖ b (scalar a * g) = kpSectionLinearCartanTest E ϖ b g := by
  have hk : (scalar a : GeneralLinear (r+1) E.Carrier) ∈ sphericalOpenSubgroup E r := by
    change (scalar a : GeneralLinear (r+1) E.Carrier) ∈ (sphericalOpenSubgroup E r).toSubgroup
    have hJ : (sphericalOpenSubgroup E r).toSubgroup =
        GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers E.Carrier) :=
      integralSubgroup_eq_entrywise _
    rw [hJ]
    rw [← diagonalUnits_const_eq_scalar, diagonalUnits_mem_integralSubgroup_iff]
    intro i
    exact mem_unitGroup_of_pow_mem (NeZero.ne n) (by rw [ha]; exact Subgroup.one_mem _)
  exact congrArg (fun z : ℂ => (kpDiagonalHalfModulus E.Carrier (uniformizerDiagonal ϖ b.val) : ℂ) • z)
    ((doubleCosetIndicator_mem (sphericalOpenSubgroup E r) (sphericalOpenSubgroup_isCompact E r)
      (diagonalUnits (uniformizerDiagonal ϖ b.val))).1 ⟨_,hk⟩ g)

/-- With one family of auxiliary tests fixed, comparison for the regular
combinations at all odd indices implies comparison for one Cartan assembly
at index one. -/
def HasKPSectionTraceReplacement {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    {n r : ℕ} [NeZero n] {hζK : (primitiveRoots n K).Nonempty} {c : ℤ}
    {C : KPTraceCoverData hζK (r+1) c} {v w : Global.FinitePlace K} {x : RationalGL K (r+1)}
    (A : KPSectionAuxiliaries C v w x)
    [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
    (m : Measure (GeneralLinear (r+1) ℂ)) [m.IsHaarMeasure] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (L : SectionTestIndex r → GeneralLinear (r+1) (KTheory.placeCompletion K (.inl v)) → ℂ)
    (U : SectionTestIndex r → (C.datum.localCocycle (.inl v)).Extension → ℂ) : Prop :=
  (∀ a k f u l t, A.Assembled m (L (some a)) (U (some a)) (2*k+1) f u →
    KPSectionOperatorTraces C α f u l t → l = ((n : ℂ) * kpSectionSplitScale n α) * t) →
  ∃ f u l t, A.Assembled m (L none) (U none) 1 f u ∧ KPSectionOperatorTraces C α f u l t ∧
    l = ((n : ℂ) * kpSectionSplitScale n α) * t

/-- Spectral replacement for the transported family of compact Cartan tests
and strict combinations, with the other finite tests fixed. -/
def KPSectionTraceReplacementStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : PadicField.{0} p) [CharZero E.Carrier]
    (r n : ℕ) [NeZero n] [Fintype (rootsOfUnity n E.Carrier)] (hn : (n : E.Carrier) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear (r+1) E.Carrier) (rootsOfUnity n E.Carrier))
    (H : E.Carrierˣ →* E.Carrierˣ →* rootsOfUnity n E.Carrier) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (hD : IsKPNormalizedIntegralSplitData (κ.pointwiseMul (determinantTwist H c)) D hn)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n E.Carrier))
    (ϖ : E.Carrierˣ) (b : SphericalDominantExponents r) (hζ : (primitiveRoots n E.Carrier).Nonempty),
    LocalField.residueNormalizedAbsoluteValue E.Carrier (n : E.Carrier) = 1 →
    (H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹) →
    (∀ s u : Fin (r+1) → E.Carrierˣ, κ (diagonalUnits s, diagonalUnits u) = torusPairing H 0 s u) →
    n.Coprime (residueChar E.Carrier) → IsUniformizingElement (ValuativeRel.valuation E.Carrier) ϖ →
    HasKPStandardGenerators E.Carrier r ϖ → 2 ≤ r+1 →
    ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (hζK : (primitiveRoots n K).Nonempty)
      (C : KPTraceCoverData hζK (r+1) c) (v : Global.FinitePlace K)
      (e : E.Carrier ≃+* (HeightOneSpectrum.adicAbv K v).Completion) (P : KPSectionPlaceEquiv e κ H c ε C),
      Continuous e → Continuous e.symm →
      ∀ [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
        (m : Measure (GeneralLinear (r+1) ℂ)) [m.IsHaarMeasure] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
        (x : RationalGL K (r+1)), IsRegularElliptic (x ^ n) → ∀ w : Global.FinitePlace K, w ≠ v →
        ∀ A : KPSectionAuxiliaries C v w x, HasKPSectionTraceReplacement A m α
          (sectionPlaceLinear E ϖ b e) (sectionPlaceCover E D hD ϖ b e P)

/-- Use the geometric comparison on the strict combinations, replace them
spectrally, then extract the compact Cartan identity. -/
theorem kpSectionCompactCartanMatch_of_traceReplacement (h : KPSectionTraceReplacementStatement) :
    KPSectionCompactCartanMatchStatement := by
  intro p _ E _ n _ _ hζ hn hn1 hA H hH r hr c hc ψ hψ κ σ D hD ε ϖ hϖ hgen b y a hy _
  obtain ⟨K, _, _, _, hζK, v, e, he, he'⟩ := kpCompletionWithRoots E.Carrier n hζ
  obtain ⟨C, ⟨P⟩⟩ := exists_kpSectionPlaceEquiv hζ hζK e he he' hn H hH hr c hc ψ hψ ε
  have hskew (x y : E.Carrierˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, kpHilbertPairing_skew hζ H hH x y, inv_inv, inv_mul_cancel]
  have hκ (s u : Fin (r+1) → E.Carrierˣ) :
      κ (diagonalUnits s, diagonalUnits u) = torusPairing H 0 s u :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun _ => hψ _) hskew s u
  have hnp := coprime_residueChar_of_abs_eq_one hn1
  let : MeasurableSpace (GeneralLinear (r+1) ℂ) := borel _
  let : BorelSpace (GeneralLinear (r+1) ℂ) := ⟨rfl⟩
  let m : Measure (GeneralLinear (r+1) ℂ) := Measure.haar
  let α : Measure ℝ≥0ˣ := Measure.haar
  let := C.topology
  have hcomp : HasKPSectionPowerTraceComparison C v m α 1 (sectionPlaceLinear E ϖ b e none)
      (sectionPlaceCover E D hD ϖ b e P none) := by
    intro x hx w hw A
    apply h p E r n hn κ H c D hD ε ϖ b hζ hn1 hH hκ hnp hϖ hgen hr K hζK C v e P he he' m α x hx w hw A
    intro z k f u l t ha ht
    apply ha.compare hw (sectionPlace_test E D hD ϖ b e P he he' (some z)).1 _ ht
    exact P.finiteMatch he he' hn (sectionFamily_match E κ H c D hD ε ϖ b hζ hH hκ hnp hϖ z)
  exact P.match_of_powerTraceComparison he he' hn D (kpSectionLinearCartanTest E ϖ b)
    (kpSectionCoverCartanTest hD ε.val a) (sectionPlace_test E D hD ϖ b e P he he' none).1
    (kpSectionLinearCartanTest_scalar E ϖ b) hcomp y hy

theorem kpSphericalOrbitalTransfer_of_traceReplacement (h : KPSectionTraceReplacementStatement) :
    KPSphericalOrbitalTransferStatement :=
  kpSphericalOrbitalTransfer_of_compact_cartan (kpSectionCompactCartanMatch_of_traceReplacement h)

end Langlands.KazhdanPatterson
