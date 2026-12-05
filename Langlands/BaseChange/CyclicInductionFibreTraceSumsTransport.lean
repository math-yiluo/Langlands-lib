import Langlands.BaseChange.CyclicInductionFibreLowerTraceTransport

/-! # Transport of the two trace sums for a cyclic induction fibre -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Langlands.Automorphic Langlands.Global Langlands.JacquetLanglands
open MeasureTheory HarmonicAnalysis
open scoped NumberField

universe u v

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

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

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

set_option maxHeartbeats 1500000 in
/-- Both sums of local character traces have the same termwise values after transporting
the measures and tests, with the conjugated intertwiners on the lower side. -/
def CyclicInductionFibreTraceSumsTransportStatement : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (p : FinitePlace K) (w : FinitePlace L) (n r N : ℕ) (hn : n + 1 = N)
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (φ : p.adicCompletion K ≃+* F) (hφ : Continuous φ) (hφ' : Continuous φ.symm)
    (θ : E ≃+* w.adicCompletion L) (hθ : Continuous θ) (hθ' : Continuous θ.symm)
    (κ : Fˣ →* Circle) (x : GeneralLinear N F),
    let eG := (fibreReindexedGroupEquiv p φ hφ hφ' hn).symm.trans (continuousInnerEquiv x)
    let eH := (generalLinearRingEquiv (n := r + 1) θ hθ hθ').symm
    ∀ (μG : Measure (GeneralLinear (n + 1) (p.adicCompletion K))) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear (r + 1) (w.adicCompletion L))) [μH.IsHaarMeasure]
      (I J : Type) (ρ : I → CuspidalOperatorRealization L r)
      (Ξ : J → CuspidalOperatorRealization K n)
      (Q : ∀ i, CuspidalSpectralPresentation.{0, 0} (ρ i))
      (D : ∀ j, CuspidalSpectralPresentation.{0, 0} (Ξ j))
      (hQ : ∀ i, IsAdmissible ((Q i).localComponent w).representation)
      (hD : ∀ j, IsAdmissible ((D j).localComponent p).representation)
      (A : ∀ j, Module.End ℂ ((D j).localComponent p).Space),
      (∀ j, IsKappaIntertwiner (κ.comp (Units.map φ.toMonoidHom))
        ((D j).localComponent p).representation (A j)) →
      ∃ (hQ' : ∀ i, IsAdmissible (presentationComponentVia (Q i) w θ))
        (hD' : ∀ j, IsAdmissible (presentationComponentReindexed (D j) p φ hn))
        (B : ∀ j, Module.End ℂ ((D j).localComponent p).Space),
        (∀ j, IsKappaIntertwiner κ (presentationComponentReindexed (D j) p φ hn) (B j)) ∧
        letI := eG.isHaarMeasure_map μG
        letI := eH.isHaarMeasure_map μH
        ∀ (a : I → ℂ) (c : J → ℂ) (Φ : SchwartzBruhat (GeneralLinear N F))
          (f : SchwartzBruhat (GeneralLinear (r + 1) E)) (s : ℂ),
        (HasSum (fun i => a i * Character.distribution (μH.map eH)
          (presentationComponentVia (Q i) w θ) (hQ' i) f) s ↔
          HasSum (fun i => a i * Character.distribution μH ((Q i).localComponent w).representation
            (hQ i) (Hecke.TestFunction.pullback eH.toHomeomorph f)) s) ∧
        (HasSum (fun j => c j * twistedDistribution (μG.map eG)
          (presentationComponentReindexed (D j) p φ hn) (hD' j) (B j) Φ) s ↔
          HasSum (fun j => c j * twistedDistribution μG ((D j).localComponent p).representation
            (hD j) (A j) (Hecke.TestFunction.pullback eG.toHomeomorph Φ)) s)

set_option maxHeartbeats 2500000 in
theorem cyclicInductionFibreTraceSumsTransport :
    CyclicInductionFibreTraceSumsTransportStatement.{u, v} := by
  intro K L _ _ _ _ _ _ p w n r N hn F _ _ _ _ E _ _ _ _ φ hφ hφ' θ hθ hθ' κ x
    eG eH μG _ μH _ I J ρ Ξ Q D hQ hD A hA
  choose hD' B hB hDt using fun j =>
    cyclicInductionFibreLowerTraceTransport K n (Ξ j) (D j) p F φ hφ hφ' N hn (hD j)
      κ (A j) (hA j) x
  choose hQ' hQt using fun i =>
    fibreOrdinaryDistributionTransport L r (ρ i) (Q i) w E θ hθ hθ' (hQ i)
  refine ⟨hQ', hD', B, hB, ?_⟩
  let e := generalLinearRingEquiv (n := r + 1) θ hθ hθ'
  let : (μG.map eG).IsHaarMeasure := eG.isHaarMeasure_map μG
  let : (μH.map eH).IsHaarMeasure := eH.isHaarMeasure_map μH
  let : ((μH.map eH).map e).IsHaarMeasure := e.isHaarMeasure_map (μH.map eH)
  have hμ : (μH.map eH).map e = μH :=
    MeasurableEquiv.map_map_symm e.toHomeomorph.toMeasurableEquiv
  intro a c Φ f s
  constructor
  · rw [show (fun i => a i * Character.distribution (μH.map eH)
          (presentationComponentVia (Q i) w θ) (hQ' i) f) =
        (fun i => a i * Character.distribution μH ((Q i).localComponent w).representation
          (hQ i) (Hecke.TestFunction.pullback eH.toHomeomorph f)) from ?_]
    funext i
    apply congrArg (a i * ·)
    refine (hQt i (μH.map eH) f).trans ?_
    simp only [← twistedDistribution_one]
    exact congrArg (fun T : Distribution _ => T (Hecke.TestFunction.pullback eH.toHomeomorph f))
      (TwistedLeviPaleyWiener.twistedDistribution_congr_measure hμ
        ((Q i).localComponent w).representation (hQ i) 1)
  · rw [show (fun j => c j * twistedDistribution (μG.map eG)
          (presentationComponentReindexed (D j) p φ hn) (hD' j) (B j) Φ) =
        (fun j => c j * twistedDistribution μG ((D j).localComponent p).representation
          (hD j) (A j) (Hecke.TestFunction.pullback eG.toHomeomorph Φ)) from ?_]
    funext j
    exact congrArg (c j * ·) (hDt j μG Φ)

end Langlands.BaseChange
