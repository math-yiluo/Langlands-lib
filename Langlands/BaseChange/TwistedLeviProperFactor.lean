import Langlands.BaseChange.TwistedLeviInductionTensor
import Langlands.BaseChange.TwistedLeviPaleyWiener
import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.BaseChange.TwistedSingleBlock
import Langlands.Group.GL.OneBlockShape
import Langlands.Representation.Geometric.ProductLeviSupportCut
import Langlands.AllField.Representation.Parabolic.QuotientCompactProof
import Langlands.Representation.CompactCoefficient.CompactFormalDegreeHaarScalingProof

/-! # A proper induced factor in a twisted Levi trace -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open MeasureTheory HarmonicAnalysis GeneralLinear Geometric Induction
open scoped NNReal

universe u v z

section Scaling

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]

private theorem twistedDistribution_eq_smul_of_measure
    (μ₀ μ : Measure G) [IsFiniteMeasureOnCompacts μ₀] [μ₀.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {r : ℝ≥0} (hr : μ = r • μ₀)
    {V : Type z} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsAdmissible ρ) (A : Module.End ℂ V) :
    twistedDistribution μ ρ hρ A = ((r : ℝ) : ℂ) • twistedDistribution μ₀ ρ hρ A := by
  subst μ
  apply LinearMap.ext
  intro f
  rw [← twistedDistribution_smul, twistedDistribution_apply, twistedDistribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  change Hecke.integratedAction (r • μ₀) ρ hρ.1 f (A w) =
    Hecke.integratedAction μ₀ ρ hρ.1 f (((r : ℝ) : ℂ) • A w)
  rw [map_smul]
  exact Renard.CompactRepresentation.integratedAction_nnreal_smul_measure μ₀ r ρ hρ.1 f (A w)

end Scaling

variable {F : Type u} [CommRing F] [TopologicalSpace F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
  (σ : E ≃ₐ[F] E)

local instance (m : ℕ) : T2Space (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_t2Space E m
local instance (m : ℕ) : LocallyCompactSpace (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace E m
local instance (m : ℕ) : TotallyDisconnectedSpace (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
local instance (m : ℕ) : SecondCountableTopology (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_secondCountableTopology E m
local instance (m : ℕ) : NonarchimedeanGroup (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_nonarchimedean E m
local instance (m : ℕ) : MeasurableSpace (GeneralLinear m E) := borel _
local instance (m : ℕ) : BorelSpace (GeneralLinear m E) := ⟨rfl⟩

private structure InducingPair (m : ℕ) where
  shape : BlockShape m
  carrier : Type z
  addGroup : AddCommGroup carrier
  module : Module ℂ carrier
  ρ : Representation ℂ (shape.Levi E) carrier
  admissible : IsAdmissible ρ
  irreducible : ρ.IsIrreducible
  operator : ρ.Equiv (ρ.comp (leviAut σ shape).toMonoidHom)
  inducedAdmissible : IsAdmissible (smoothInduced (shape.parabolic E)
    (ρ.comp (shape.leviProjection E)))

attribute [local instance] InducingPair.addGroup InducingPair.module

section Factor

variable {m : ℕ}

private abbrev InducingPair.induced (D : InducingPair.{u,v,z} σ m) :=
  smoothInduced (D.shape.parabolic E) (D.ρ.comp (D.shape.leviProjection E))

private abbrev InducingPair.inducedOperator (D : InducingPair.{u,v,z} σ m) :=
  TwistedPaleyWiener.inducedSigmaIntertwiner σ D.shape D.ρ D.operator

private abbrev InducingPair.distribution (D : InducingPair.{u,v,z} σ m)
    (ν : Measure (GeneralLinear m E)) [ν.IsHaarMeasure] : Distribution (GeneralLinear m E) :=
  twistedDistribution ν D.induced D.inducedAdmissible D.inducedOperator.toLinearMap

private def oneBlockPair (hm : 0 < m) {W : Type z} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear m E) W) (hπ : IsAdmissible π)
    (hIrr : π.IsIrreducible) (A : SigmaIntertwiner σ m π) : InducingPair.{u,v,z} σ m := by
  let C := CuspidalSupport.LeviAdmissibility.oneBlock m hm
  have hC : C.length = 1 := rfl
  let e := C.singleBlockLeviEquivContinuous hC E
  let ρ : Representation ℂ (C.Levi E) W := π.comp e.toMonoidHom
  have he (g : C.Levi E) : e (leviAut σ C g) = entrywiseAut σ m (e g) :=
    (entrywiseAut_leviEmbedding σ C g).symm
  let A' : Representation.Equiv ρ (ρ.comp (leviAut σ C).toMonoidHom) :=
    Representation.Equiv.mk A.toLinearEquiv fun g => by
      change A.toLinearMap ∘ₗ π (e g) = π (e (leviAut σ C g)) ∘ₗ A.toLinearMap
      rw [he]
      exact A.isIntertwining' (e g)
  let ev := smoothInducedTopEquiv (C.parabolic E) (C.singleBlock_parabolic_eq_top hC E)
    (ρ.comp (C.leviProjection E)) π
    (fun p => congrArg π (C.singleBlock_leviEmbedding_projection hC E p)) hπ.1
  exact ⟨C, W, inferInstance, inferInstance, ρ, isAdmissible_comp_continuousMulEquiv π e hπ,
    (isIrreducible_comp_continuousMulEquiv_iff π e).mpr hIrr, A',
    isAdmissible_of_equiv ev.symm hπ⟩

set_option maxHeartbeats 800000 in
private theorem oneBlockPair_distribution (hm : 0 < m) {W : Type z} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear m E) W) (hπ : IsAdmissible π)
    (hIrr : π.IsIrreducible) (A : SigmaIntertwiner σ m π)
    (ν : Measure (GeneralLinear m E)) [ν.IsHaarMeasure] :
    (oneBlockPair σ hm π hπ hIrr A).distribution σ ν = twistedDistribution ν π hπ A.toLinearMap := by
  let D := oneBlockPair σ hm π hπ hIrr A
  let C := D.shape
  have hC : C.length = 1 := rfl
  let ev := smoothInducedTopEquiv (C.parabolic E) (C.singleBlock_parabolic_eq_top hC E)
    (D.ρ.comp (C.leviProjection E)) π
    (fun p => congrArg π (C.singleBlock_leviEmbedding_projection hC E p)) hπ.1
  refine twistedDistribution_eq_of_equivariant ν _ D.inducedAdmissible _ hπ _ _ ev.toLinearEquiv
    (fun g w => ev.toIntertwiningMap.isIntertwining _ _ g w) ?_
  intro w
  change eval _ _ (D.inducedOperator σ w) 1 = D.operator (eval _ _ w 1)
  calc
    _ = D.operator (eval _ _ w ((entrywiseAut σ m).symm (1 : GeneralLinear m E))) :=
      TwistedPaleyWiener.eval_inducedSigmaIntertwiner σ C D.ρ D.operator w 1
    _ = _ := by rw [map_one]

end Factor

section Product

variable {n : ℕ} (B : BlockShape n)
  [mB : MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)]
  [T2Space (B.Levi E)] [LocallyCompactSpace (B.Levi E)] [TotallyDisconnectedSpace (B.Levi E)]
  (μ : Measure (B.Levi E)) [μ.IsHaarMeasure]
  (ν : ∀ i : Fin B.length, Measure (GeneralLinear (B.size i) E)) [∀ i, (ν i).IsHaarMeasure]

include μ ν in
private def externalTraceFactor (hPi : mB = MeasurableSpace.pi) : ℂ := by
  cases hPi
  let μ₀ := Measure.pi ν
  have : μ₀.IsHaarMeasure := inferInstanceAs ((Measure.pi ν).IsHaarMeasure)
  exact (((Measure.haarScalarFactor μ μ₀ : ℝ≥0) : ℝ) : ℂ)

set_option maxHeartbeats 800000 in
private theorem externalTraceFactor_apply (hPi : mB = MeasurableSpace.pi)
    (V : Fin B.length → Type z) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) E) (V i))
    (hρ : ∀ i, IsAdmissible (ρ i)) (A : ∀ i, Module.End ℂ (V i))
    (f : ∀ i, SchwartzBruhat (GeneralLinear (B.size i) E)) :
    twistedDistribution μ (FiniteTensor.external ρ) (FiniteTensor.isAdmissible_external ρ hρ)
        (PiTensorProduct.map A) (SchwartzBruhat.piTensor f) =
      externalTraceFactor B μ ν hPi * ∏ i, twistedDistribution (ν i) (ρ i) (hρ i) (A i) (f i) := by
  cases hPi
  let μ₀ := Measure.pi ν
  have : μ₀.IsHaarMeasure := inferInstanceAs ((Measure.pi ν).IsHaarMeasure)
  have hμ := Measure.isMulLeftInvariant_eq_smul μ μ₀
  rw [twistedDistribution_eq_smul_of_measure μ₀ μ hμ, LinearMap.smul_apply]
  change _ * twistedDistribution (Measure.pi ν) (FiniteTensor.external ρ)
    (FiniteTensor.isAdmissible_external ρ hρ) (PiTensorProduct.map A) (SchwartzBruhat.piTensor f) = _
  rw [twistedDistribution_external_piTensor ν ρ hρ A f]
  rfl

set_option maxHeartbeats 1200000 in
/-- If one factor trace is in the proper-induction span for that factor,
the external tensor trace is in the proper-induction span for the Levi. -/
theorem twistedDistribution_external_mem_leviProperInducedSpan
    {V : Fin B.length → Type z} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) E) (V i))
    (hπ : ∀ i, IsAdmissible (π i)) (hπirr : ∀ i, (π i).IsIrreducible)
    (A : ∀ i, SigmaIntertwiner σ (B.size i) (π i)) (j : Fin B.length)
    (hj : twistedDistribution (ν j) (π j) (hπ j) (A j).toLinearMap ∈
      sigmaProperInducedSpan.{u,v,z} σ (ν j)) :
    twistedDistribution μ (FiniteTensor.external π) (FiniteTensor.isAdmissible_external π hπ)
        (leviTensorIntertwiner σ B A).toLinearMap ∈ leviProperInducedSpan.{u,v,z} σ B μ := by
  classical
  have hPi : mB = MeasurableSpace.pi :=
    (@BorelSpace.measurable_eq _ _ mB inferInstance).trans
      (@BorelSpace.measurable_eq _ _ MeasurableSpace.pi Pi.borelSpace).symm
  let c := externalTraceFactor B μ ν hPi
  let Θ (i : Fin B.length) :=
    twistedDistribution (ν i) (π i) (hπ i) (A i).toLinearMap
  let testProduct (f : ∀ i, SchwartzBruhat (GeneralLinear (B.size i) E)) :=
    ∏ i ∈ Finset.univ.erase j, Θ i (f i)
  let liftable : Submodule ℂ (Distribution (GeneralLinear (B.size j) E)) :=
    { carrier := {d | ∃ D ∈ leviProperInducedSpan.{u,v,z} σ B μ,
        ∀ f, D (SchwartzBruhat.piTensor f) = c * d (f j) * testProduct f}
      zero_mem' := ⟨0, (leviProperInducedSpan σ B μ).zero_mem, by simp⟩
      add_mem' := by
        rintro d₁ d₂ ⟨D₁, hD₁, h₁⟩ ⟨D₂, hD₂, h₂⟩
        refine ⟨D₁ + D₂, (leviProperInducedSpan σ B μ).add_mem hD₁ hD₂, fun f => ?_⟩
        simp only [LinearMap.add_apply, h₁, h₂, mul_add, add_mul]
      smul_mem' := by
        rintro a d ⟨D, hD, h⟩
        refine ⟨a • D, (leviProperInducedSpan σ B μ).smul_mem a hD, fun f => ?_⟩
        simp only [LinearMap.smul_apply, h, smul_eq_mul]
        ring }
  have hlift : sigmaProperInducedSpan.{u,v,z} σ (ν j) ≤ liftable := by
    apply Submodule.span_le.mpr
    rintro d ⟨C, hC, X, iX, iM, Ξ, hΞ, hΞirr, AΞ, hI, rfl⟩
    let proper : InducingPair.{u,v,z} σ (B.size j) :=
      ⟨C, X, iX, iM, Ξ, hΞ, hΞirr, AΞ, hI⟩
    let trivial (i : Fin B.length) := oneBlockPair σ (B.positive i) (π i) (hπ i) (hπirr i) (A i)
    let D := Function.update trivial j proper
    have hproper : D j = proper := Function.update_self _ _ _
    have hother (i : Fin B.length) (hi : i ≠ j) : D i = trivial i :=
      Function.update_of_ne hi _ _
    let S : BlockRefinement B := fun i => (D i).shape
    have hlength : B.length < (B.flatten S).length := by
      change B.length < ∑ i, (S i).length
      have hh (i : Fin B.length) (hi : i ≠ j) : (S i).length = 1 := by
        change (D i).shape.length = 1
        rw [hother i hi]
        rfl
      have hhj : 2 ≤ (S j).length := by
        change 2 ≤ (D j).shape.length
        rw [hproper]
        exact hC
      calc
        B.length = ∑ _i : Fin B.length, 1 := by simp
        _ < ∑ i, (S i).length := Finset.sum_lt_sum (fun i _ => by
          by_cases hi : i = j
          · subst i
            omega
          · rw [hh i hi]) ⟨j, Finset.mem_univ j, hhj⟩
    let ρ (i : Fin B.length) := (D i).ρ
    let ξ := flattenedLeviTensor B S ρ
    let eL := flattenedLeviProductEquivContinuous E B S
    let : ∀ i, (ρ i).IsIrreducible := fun i => (D i).irreducible
    have hξ : IsAdmissible ξ := isAdmissible_comp_continuousMulEquiv _ eL
      (FiniteTensor.isAdmissible_external ρ (fun i => (D i).admissible))
    have hξirr : ξ.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ eL).mpr
      (FiniteTensor.isIrreducible_external ρ fun i a =>
        (admissibleSchur_scalarEndomorphism _ (D i).admissible (D i).irreducible a).exists)
    let : ∀ i, CompactSpace (LeftQuotient ((S i).parabolic E)) := fun i =>
      AllField.Parabolic.parabolicQuotientCompact E (LocalFieldData.ofInstances E) (S i)
    let op := fun i => (D i).operator
    obtain ⟨e, he⟩ := relativeInduction_tensor_twisted σ B S ρ op
    let L := leviTensorIntertwiner σ B (fun i => (D i).inducedOperator σ)
    let opξ := flattenedLeviTensorIntertwiner σ B S ρ op
    let R := relInducedSigmaIntertwiner σ B (B.flatten S) ξ opξ
    have hD := FiniteTensor.isAdmissible_external (fun i => (D i).induced)
      (fun i => (D i).inducedAdmissible)
    have hR := isAdmissible_of_equiv e hD
    let dR := twistedDistribution μ _ hR R.toLinearMap
    refine ⟨dR, twistedDistribution_mem_leviProperInducedSpan σ B μ _ (flattenedParabolic_le E B S)
      hlength ξ hξ hξirr opξ hR, fun f => ?_⟩
    have htrace := twistedDistribution_eq_of_equivariant μ _ hD _ hR L.toLinearMap
      R.toLinearMap e.toLinearEquiv
      (fun g w => e.toIntertwiningMap.isIntertwining _ _ g w) he
    have hslot : (D j).distribution σ (ν j) = proper.distribution σ (ν j) :=
      congrArg (fun p : InducingPair.{u,v,z} σ (B.size j) => p.distribution σ (ν j)) hproper
    have hrest : ∏ i ∈ Finset.univ.erase j, (D i).distribution σ (ν i) (f i) = testProduct f := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hother i (Finset.ne_of_mem_erase hi)]
      exact LinearMap.congr_fun (oneBlockPair_distribution σ (B.positive i) (π i) (hπ i)
        (hπirr i) (A i) (ν i)) (f i)
    calc
      dR (SchwartzBruhat.piTensor f) =
          twistedDistribution μ _ hD L.toLinearMap (SchwartzBruhat.piTensor f) :=
        LinearMap.congr_fun htrace.symm _
      _ = c * ∏ i, (D i).distribution σ (ν i) (f i) :=
        externalTraceFactor_apply B μ ν hPi _ (fun i => (D i).induced) (fun i => (D i).inducedAdmissible)
          (fun i => ((D i).inducedOperator σ).toLinearMap) f
      _ = c * ((D j).distribution σ (ν j) (f j) *
          ∏ i ∈ Finset.univ.erase j, (D i).distribution σ (ν i) (f i)) :=
        congrArg (c * ·) (Finset.mul_prod_erase Finset.univ
          (fun i => (D i).distribution σ (ν i) (f i)) (Finset.mem_univ j)).symm
      _ = _ := by rw [hslot, hrest, mul_assoc]
  obtain ⟨d, hd, htest⟩ := hlift hj
  let dπ := twistedDistribution μ (FiniteTensor.external π) (FiniteTensor.isAdmissible_external π hπ)
    (leviTensorIntertwiner σ B A).toLinearMap
  change dπ ∈ _
  suffices d = dπ by rwa [← this]
  have heq : Set.EqOn d dπ (Set.range SchwartzBruhat.piTensor) := by
    rintro _ ⟨f, rfl⟩
    have hπf : dπ (SchwartzBruhat.piTensor f) = c * ∏ i, Θ i (f i) :=
      externalTraceFactor_apply B μ ν hPi V π hπ (fun i => (A i).toLinearMap) f
    rw [htest, hπf, mul_assoc]
    congr 1
    exact Finset.mul_prod_erase Finset.univ (fun i => Θ i (f i)) (Finset.mem_univ j)
  apply LinearMap.ext
  intro f
  apply LinearMap.eqOn_span heq
  rw [SchwartzBruhat.span_piTensor]
  exact Submodule.mem_top

end Product

end Langlands.BaseChange.TwistedLeviPaleyWiener
