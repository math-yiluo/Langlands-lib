import Langlands.Covering.KazhdanPatterson.KPSelectionSlice
import Langlands.BaseChange.SupercuspidalCuspForm

/-! # Cuspidal selection at finite places -/

noncomputable section
set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis QuotientIntegration TraceFormula JacquetLanglands

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

namespace SupercuspidalCutoff

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

private theorem detOrd_center (z : Subgroup.center (GeneralLinear n F)) :
    (n : ℤ) ∣ detOrd z.val := by
  have hz := z.property
  simp only [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨a, ha⟩ := hz
  refine ⟨(⟨⟩ : LocalFieldData F).ord (a : F), ?_⟩
  change (⟨⟩ : LocalFieldData F).ord (Matrix.GeneralLinearGroup.det z.val : F) = _
  rw [← ha, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
    Units.val_pow_eq_pow_val, ← zpow_natCast, LocalFieldData.ord_zpow]

/-- The coefficient window starting at zero is normalized on determinant slices. -/
theorem cutoffFun_normalized {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V) (ℓ : Module.Dual ℂ V) (s : V)
    {χ : Subgroup.center (GeneralLinear n F) →* ℂˣ} (hχ : HasCentralCharacterRep π χ)
    (a : ℂ) : IsDeterminantSliceNormalized χ (fun g => a * cutoffFun π ℓ s g) := by
  classical
  have hnorm (g : GeneralLinear n F) : determinantNorm F n g = 1 ↔ detOrd g = 0 := by
    change Plancherel.fieldNormUnits F (GeneralLinear.determinant g) = 1 ↔ _
    rw [Plancherel.fieldNormUnits_eq_one_iff, ← toAdd_eq_zero, Plancherel.fieldOrderUnits_toAdd]
    rfl
  constructor
  · intro z hz g
    have hz' := (hnorm _).mp hz
    simp only [cutoffFun, Set.indicator_apply, PeriodicWindow.mem_window, detOrd_mul, hz',
      zero_add, coeff_central_mul π ℓ hχ, map_inv, Units.val_inv_eq_inv_val]
    split <;> ring
  · intro z g hfg hzg
    have hmem : g ∈ PeriodicWindow.window detOrd n 0 := by
      by_contra h
      exact hfg (by simp [cutoffFun, Set.indicator_of_notMem h])
    rw [PeriodicWindow.mem_window, zero_add] at hmem
    have hzero := (hnorm _).mp hzg
    rw [detOrd_mul] at hzero
    have hd : (n : ℤ) ∣ detOrd g := by
      rw [show detOrd g = -detOrd z.val by omega]
      exact dvd_neg.mpr (detOrd_center z)
    apply (hnorm g).mpr
    exact (Int.emod_eq_of_lt hmem.1 hmem.2).symm.trans (Int.emod_eq_zero_of_dvd hd)

end SupercuspidalCutoff

/-- The supercuspidal test in `supercuspidalCuspFormReduction` also has the
normalization needed for Fourier selection. -/
theorem supercuspidalNormalizedCuspForm :
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π),
      π.IsIrreducible → GeneralLinear.IsSupercuspidal π →
      ∀ χ : Subgroup.center (GeneralLinear n F) →* ℂˣ, HasCentralCharacterRep π χ →
      ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure],
      ∃ f : SchwartzBruhat (GeneralLinear n F),
        IsDeterminantSliceNormalized χ ⇑f ∧
        HasVanishingConstantTerms (f : GeneralLinear n F → ℂ) ∧
        IsPseudoCoefficient μ χ π hπ f ∧
        (∀ (V' : Type) [AddCommGroup V'] [Module ℂ V']
          (π' : Representation ℂ (GeneralLinear n F) V') (hπ' : IsAdmissible π'),
          π'.IsIrreducible → HasCentralCharacterRep π' χ → IsEmpty (π'.Equiv π) →
          Character.distribution μ π' hπ' f = 0) ∧
        ∃ U ∈ nhds (1 : GeneralLinear n F), ∀ γ ∈ U, IsRegularElliptic γ →
          ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
            (νγ : Measure (LeftQuotient (glCentralizer γ))),
            IsCompatible (glCentralizer γ) μ μγ νγ →
            orbitalIntegral γ νγ (f : GeneralLinear n F → ℂ) ≠ 0 := by
  have hSCEO := supercuspidalCoefficientEllipticOrbital.{0, 0, 0}
  have hnear := ellipticCharacterNearOneFromTransfer squareIntegrableTransferExistence.{0, 0, 0}
  intro F _ _ _ _ _ n hn
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro V _ _ π hπ hirr hsc χ hχ μ _
  -- The cut-off coefficient of `SupercuspidalCutoff.exists_cuspForm_pseudoCoefficient`.
  let := hirr
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n F))
    π.asModule
  obtain ⟨s, hs⟩ := exists_ne (0 : V)
  obtain ⟨ℓ₀, hℓ₀, -, hℓ₀s⟩ := CompactCoefficientSemisimplicity.exists_smooth_dual_separating
    π hsc.1.1 ⊥ (a := s) (by
      change s ∉ (⊥ : Submodule ℂ V)
      simpa only [Submodule.mem_bot] using hs)
  let ℓ := SupercuspidalCutoff.formDual π ℓ₀ χ μ hn hsc hℓ₀ s
  have hℓ : IsSmoothVector π.dual ℓ :=
    SupercuspidalCutoff.isSmoothVector_formDual π ℓ₀ χ μ hn hsc hℓ₀ hχ s
  have hI := SupercuspidalCutoff.integral_cutoff_formDual_ne_zero π ℓ₀ χ μ hn hsc hℓ₀ hχ s hℓ₀s
  obtain ⟨c, hc⟩ := SupercuspidalCutoff.exists_integratedAction_cutoff_self μ π ℓ hn hsc hirr hℓ hχ
  have hcs : c s ≠ 0 := by
    intro h0
    have h := Hecke.integratedAction_dual μ π hsc.1.1
      (SupercuspidalCutoff.cutoff π ℓ hn hsc hℓ s) s ℓ
    rw [hc, h0, zero_smul, map_zero] at h
    exact hI h.symm
  let φ := SupercuspidalCutoff.cutoff π ℓ hn hsc hℓ s
  have hφtr : Character.distribution μ π hsc.1 φ = c s :=
    SupercuspidalCutoff.distribution_cutoff_self μ π ℓ hn hsc hℓ hc hs
  let f : SchwartzBruhat (GeneralLinear n F) := (c s)⁻¹ • φ
  have hf1 : Character.distribution μ π hπ f = 1 := by
    change Character.distribution μ π hsc.1 ((c s)⁻¹ • φ) = 1
    rw [map_smul, hφtr, smul_eq_mul, inv_mul_cancel₀ hcs]
  have hf0 : ∀ (V' : Type) [AddCommGroup V'] [Module ℂ V']
      (π' : Representation ℂ (GeneralLinear n F) V') (hπ' : IsAdmissible π'),
      π'.IsIrreducible → HasCentralCharacterRep π' χ → IsEmpty (π'.Equiv π) →
      Character.distribution μ π' hπ' f = 0 := by
    intro V' _ _ π' hπ' hirr' hχ' hne
    change Character.distribution μ π' hπ' ((c s)⁻¹ • φ) = 0
    rw [map_smul, SupercuspidalCutoff.distribution_cutoff_eq_zero μ π ℓ hn hsc hirr hℓ hχ π' hπ'
      hirr' hχ' hne s, smul_zero]
  refine ⟨f, SupercuspidalCutoff.cutoffFun_normalized π ℓ s hχ (c s)⁻¹,
    (SupercuspidalCutoff.hasVanishingConstantTerms_cutoff π ℓ hn hsc hℓ s).const_mul
    (c s)⁻¹, ⟨hχ, hf1, fun V' _ _ π' hπ' hirr' _ hχ' hne => hf0 V' π' hπ' hirr' hχ' hne⟩, hf0, ?_⟩
  -- The orbital integrals near `1`.
  obtain ⟨Θ, hΘ, U, hU, hUval⟩ := exists_characterValue_inv_ne_zero hnear hn π hπ hirr hsc
  refine ⟨U, hU, fun γ hγU hγ μγ _ _ νγ hν => ?_⟩
  obtain ⟨hγ0, hval⟩ := hUval γ hγU hγ
  let A : SigmaIntertwiner (1 : F ≃ₐ[F] F) n π :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ V)
      (fun g => LinearMap.ext fun v => by simp [entrywiseAut_one_apply])
  have hA : A.toLinearMap = 1 := rfl
  have hAs : A.symm.toLinearMap = 1 := rfl
  have hassoc : IsNormAssociated (1 : F ≃ₐ[F] F) 1 γ γ := by
    refine ⟨1, ?_⟩
    rw [inv_one, one_mul, mul_one, cyclicNorm_succ, cyclicNorm_zero, one_mul, pow_zero,
      entrywiseAut_one_apply]
    ext i j
    simp
  have hφ : ∀ x : GeneralLinear n F,
      φ x = determinantWindow F (n * 1) x * (ℓ : Module.Dual ℂ V) (π x⁻¹ s) := by
    intro x
    classical
    rw [Nat.mul_one, determinantWindow_self_apply, SupercuspidalCutoff.cutoff_apply,
      SupercuspidalCutoff.cutoffFun, Set.indicator_apply]
    simp only [PeriodicWindow.mem_window, zero_add]
    split_ifs <;> simp [SupercuspidalCutoff.coeff]
  have hΘ' : HasTwistedCharacterValue π hsc.1 A.symm.toLinearMap γ⁻¹ Θ := by
    rw [hAs, hasTwistedCharacterValue_one_iff]
    exact hval
  obtain ⟨hsupp, hint⟩ := hSCEO F F (1 : F ≃ₐ[F] F) 1 n isCyclicAlgebra_one hn π hsc hirr A μ s
    ⟨ℓ, hℓ⟩ φ hφ γ γ hassoc hγ Θ hΘ'
  rw [hA, twistedDistribution_one, hφtr] at hint
  have hpt : ∀ x : GeneralLinear n F,
      determinantWindow F n x * (f : GeneralLinear n F → ℂ) (x⁻¹ * γ * x) =
        (c s)⁻¹ * (determinantWindow F (n * 1) x *
          (ℓ : Module.Dual ℂ V) (π (x⁻¹ * γ * entrywiseAut (1 : F ≃ₐ[F] F) n x)⁻¹ s)) := by
    intro x
    have hy : SupercuspidalCutoff.detOrd (x⁻¹ * γ * x) = 0 := by
      rw [SupercuspidalCutoff.detOrd_mul, SupercuspidalCutoff.detOrd_mul,
        SupercuspidalCutoff.detOrd_inv, hγ0]
      ring
    have hmem : x⁻¹ * γ * x ∈ PeriodicWindow.window SupercuspidalCutoff.detOrd n 0 := by
      rw [PeriodicWindow.mem_window, hy]
      constructor <;> omega
    change determinantWindow F n x * ((c s)⁻¹ * SupercuspidalCutoff.cutoffFun π ℓ s
      (x⁻¹ * γ * x)) = _
    rw [SupercuspidalCutoff.cutoffFun, Set.indicator_of_mem hmem, Nat.mul_one,
      entrywiseAut_one_apply]
    simp only [SupercuspidalCutoff.coeff]
    ring
  have hcomp : HasCompactSupport fun x : GeneralLinear n F =>
      determinantWindow F n x * (f : GeneralLinear n F → ℂ) (x⁻¹ * γ * x) := by
    rw [funext hpt]
    exact hsupp.mul_left (f := fun _ => (c s)⁻¹)
  have hwin := determinantWindowOrbitalIntegral γ μ μγ νγ hn hν (f : GeneralLinear n F → ℂ)
    f.2.1.continuous hcomp
  rw [funext hpt, integral_const_mul, hint, mul_comm Θ, ← mul_assoc, inv_mul_cancel₀ hcs,
    one_mul] at hwin
  intro hO
  rw [hO, smul_zero] at hwin
  exact hΘ hwin

end Langlands.BaseChange

namespace Langlands.TraceFormula.DiscreteSeriesSelection

open MeasureTheory HarmonicAnalysis Langlands.Global Langlands.BaseChange
open Langlands.JacquetLanglands GeneralLinear

/-- Simultaneous cuspidality and selection for a square-integrable supercuspidal. -/
def KPSupercuspidalSelectionStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : FinitePlace K) (r : ℕ),
    letI : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
    haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).localField
    letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) (r + 1)
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion K)) V),
      IsAdmissible ρ → ρ.IsIrreducible → JacquetLanglands.IsSquareIntegrable ρ →
      IsSupercuspidal ρ →
      ∃ φ : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K)),
        IsKPSelectionTest v r ρ φ ∧ HasVanishingConstantTerms ⇑φ

theorem kpSupercuspidalSelection : KPSupercuspidalSelectionStatement := by
  intro K _ _ v r V _ _ ρ hρ hirr hsq hsc
  let : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion K) :=
    (CompletionPadic.topologicalData v).localField
  let : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology (v.adicCompletion K) (r + 1)
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  -- the unitary central character `χ` of `ρ`
  let := centralQuotientMeasurableSpace (v.adicCompletion K) (r + 1)
  have := centralQuotientBorelSpace (v.adicCompletion K) (r + 1)
  obtain ⟨μZ, hμZ⟩ := exists_isHaarMeasure_centralQuotient (v.adicCompletion K) (r + 1)
  obtain ⟨c, -⟩ := (hsq μZ).2
  let χ := c.character
  have hcc : HasCentralCharacterRep ρ χ := c.acts
  let μ₀ : Measure (GeneralLinear (r + 1) (v.adicCompletion K)) := Measure.haar
  obtain ⟨f, hn, hc, -, hkill, horb⟩ := supercuspidalNormalizedCuspForm
    (v.adicCompletion K) (r + 1) (Nat.succ_pos r) V ρ hρ hirr hsc χ hcc μ₀
  obtain ⟨φ, hφ, hφc⟩ := kpSelectionSlice K v r V ρ χ c.norm_eq_one μ₀ f hn
    (fun W _ _ σ hσ hi _ hχ hne => by
      by_contra! h
      exact hne (hkill W σ hσ hi hχ h)) horb
  exact ⟨φ, hφ, hφc hc⟩

end Langlands.TraceFormula.DiscreteSeriesSelection
