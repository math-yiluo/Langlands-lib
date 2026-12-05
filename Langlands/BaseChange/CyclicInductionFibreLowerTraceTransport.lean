import Langlands.BaseChange.CyclicInductionFibreLocalTransport
import Langlands.BaseChange.CyclicInductionFibreTwistedConjugation
import Langlands.BaseChange.TwistedPaleyWienerReduction

/-! # The lower fibre trace in the prescribed local coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Langlands.Automorphic Langlands.Global Langlands.JacquetLanglands
open MeasureTheory HarmonicAnalysis
open scoped NumberField

universe u

private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance {K : Type} [Field K] [NumberField K] {n : ℕ}
    {p : FinitePlace K} (Q : LocalRealization K n p) : AddCommGroup Q.Space :=
  Submodule.addCommGroup _

private local instance {K : Type} [Field K] [NumberField K] (p : FinitePlace K) :
    ValuativeRel (p.adicCompletion K) :=
  FiniteCompletion.valuativeRel p

private local instance {K : Type} [Field K] [NumberField K] (p : FinitePlace K) :
    IsNonarchimedeanLocalField (p.adicCompletion K) :=
  FiniteCompletion.isNonarchimedeanLocalField p

private local instance {R : Type*} [Field R] [ValuativeRel R] [TopologicalSpace R]
    [IsNonarchimedeanLocalField R] (n : ℕ) : T2Space (GeneralLinear n R) :=
  LocalFieldTopology.generalLinear_t2Space R n

private local instance {R : Type*} [Field R] [ValuativeRel R] [TopologicalSpace R]
    [IsNonarchimedeanLocalField R] (n : ℕ) : LocallyCompactSpace (GeneralLinear n R) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace R n

private local instance {R : Type*} [Field R] [ValuativeRel R] [TopologicalSpace R]
    [IsNonarchimedeanLocalField R] (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n R) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace R n

private local instance {R : Type*} [Field R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) :=
  borel _

private local instance {R : Type*} [Field R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) :=
  ⟨rfl⟩

private theorem determinant_fibreReindexedGroupEquiv
    {K : Type} [Field K] [NumberField K] (p : FinitePlace K)
    {F : Type u} [Field F] [TopologicalSpace F]
    (φ : p.adicCompletion K ≃+* F) (hφ : Continuous φ) (hφ' : Continuous φ.symm)
    {n N : ℕ} (hn : n + 1 = N) (g : GeneralLinear N F) :
    Units.map φ (GeneralLinear.determinant (fibreReindexedGroupEquiv p φ hφ hφ' hn g)) =
      GeneralLinear.determinant g := by
  let x := (GeneralLinear.reindex (R := F) (finCongr hn)).symm g
  change Units.map φ (Matrix.GeneralLinearGroup.det
    (Matrix.GeneralLinearGroup.map φ.symm.toRingHom x)) = Matrix.GeneralLinearGroup.det g
  rw [Matrix.GeneralLinearGroup.map_det]
  change Units.map φ (Units.map φ.symm.toMonoidHom x.det) = g.det
  rw [show Units.map φ (Units.map φ.symm.toMonoidHom x.det) = x.det from
    (Units.mapEquiv φ.toMulEquiv).apply_symm_apply x.det]
  apply Units.ext
  exact Matrix.det_submatrix_equiv_self (finCongr hn) g.val

set_option maxHeartbeats 1500000 in
/-- Relabelling the rank, transporting the completion, and then changing the restriction
basis carry a lower twisted trace to the coordinates of the local fibre identity. -/
def CyclicInductionFibreLowerTraceTransportStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (n : ℕ) (S : CuspidalOperatorRealization K n)
    (D : CuspidalSpectralPresentation.{0, 0} S) (p : FinitePlace K)
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (φ : p.adicCompletion K ≃+* F) (hφ : Continuous φ) (hφ' : Continuous φ.symm)
    (N : ℕ) (hn : n + 1 = N) (hD : IsAdmissible (D.localComponent p).representation)
    (κ : Fˣ →* Circle) (A : Module.End ℂ (D.localComponent p).Space),
    IsKappaIntertwiner (κ.comp (Units.map φ.toMonoidHom)) (D.localComponent p).representation A →
    ∀ x : GeneralLinear N F,
      let e := (fibreReindexedGroupEquiv p φ hφ hφ' hn).symm.trans (continuousInnerEquiv x)
      ∃ (h : IsAdmissible (presentationComponentReindexed D p φ hn))
        (B : Module.End ℂ (D.localComponent p).Space),
        IsKappaIntertwiner κ (presentationComponentReindexed D p φ hn) B ∧
        ∀ (μ : Measure (GeneralLinear (n + 1) (p.adicCompletion K))) [μ.IsHaarMeasure]
          (f : SchwartzBruhat (GeneralLinear N F)),
          letI := e.isHaarMeasure_map μ
          twistedDistribution (μ.map e) (presentationComponentReindexed D p φ hn) h B f =
            twistedDistribution μ (D.localComponent p).representation hD A
              (Hecke.TestFunction.pullback e.toHomeomorph f)

set_option maxHeartbeats 2500000 in
theorem cyclicInductionFibreLowerTraceTransport :
    CyclicInductionFibreLowerTraceTransportStatement.{u} := by
  intro K _ _ _ n S D p F _ _ _ _ φ hφ hφ' N hn hD κ A hA x e
  let a := fibreReindexedGroupEquiv p φ hφ hφ' hn
  let c := continuousInnerEquiv x
  let π := presentationComponentReindexed D p φ hn
  obtain ⟨h, ha⟩ := fibreTwistedDistributionTransport K n S D p F φ hφ hφ' N hn hD
  have hA' : IsKappaIntertwiner κ π A := by
    refine ⟨hA.1, fun g => ?_⟩
    have hAg := hA.2 (a g)
    change (π g).comp A =
      (κ (Units.map φ (GeneralLinear.determinant (a g))) : ℂ) • A.comp (π g) at hAg
    rwa [determinant_fibreReindexedGroupEquiv p φ hφ hφ' hn] at hAg
  obtain ⟨B, hB, hc⟩ := cyclicInductionFibreTwistedConjugation F N _ π h κ A hA' x
  refine ⟨h, B, hB, ?_⟩
  intro μ _ f
  let μ' := μ.map a.symm
  let : μ'.IsHaarMeasure := a.symm.isHaarMeasure_map μ
  let : (μ'.map c).IsHaarMeasure := c.isHaarMeasure_map μ'
  let : (μ'.map a).IsHaarMeasure := a.isHaarMeasure_map μ'
  let : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have hμc : μ.map e = μ'.map c := by
    change μ.map (c ∘ a.symm) = (μ.map a.symm).map c
    exact (Measure.map_map c.continuous.measurable a.symm.continuous.measurable).symm
  have hμa : μ'.map a = μ :=
    MeasurableEquiv.map_map_symm a.toHomeomorph.toMeasurableEquiv
  have hf : Hecke.TestFunction.pullback a.symm.toHomeomorph
      (Hecke.TestFunction.pullback c.toHomeomorph f) = Hecke.TestFunction.pullback e.toHomeomorph f := by
    ext g
    rfl
  calc
    twistedDistribution (μ.map e) π h B f =
        twistedDistribution (μ'.map c) π h B f :=
      congrArg (fun T : Distribution _ => T f)
        (TwistedLeviPaleyWiener.twistedDistribution_congr_measure hμc π h B)
    _ = twistedDistribution μ' π h A (Hecke.TestFunction.pullback c.toHomeomorph f) := hc μ' f
    _ = twistedDistribution (μ'.map a) (D.localComponent p).representation hD A
        (Hecke.TestFunction.pullback e.toHomeomorph f) := by
      rw [← hf]
      exact ha μ' A _
    _ = twistedDistribution μ (D.localComponent p).representation hD A
        (Hecke.TestFunction.pullback e.toHomeomorph f) :=
      congrArg (fun T : Distribution _ => T (Hecke.TestFunction.pullback e.toHomeomorph f))
        (TwistedLeviPaleyWiener.twistedDistribution_congr_measure hμa
          (D.localComponent p).representation hD A)

end Langlands.BaseChange
