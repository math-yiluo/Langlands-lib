import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.BaseChange.OrbitalMeasureExistence
import Langlands.BaseChange.RegularCyclicTwistedOrbit
import Langlands.BaseChange.SigmaInducedIntertwiner
import Langlands.BaseChange.TwistedCharacter.GeneralLinearUnimodular
import Langlands.BaseChange.TwistedTemperedOrbitalDensityStatement
import Langlands.LocalField.FiniteExtensionModuleTopology
import Langlands.Representation.CompactCoefficient.CompactFormalDegreeHaarScalingProof
import Langlands.TraceFormula.PiTwistedOrbitalIntegralProof

/-! # Twisted tempered trace detection on a standard Levi -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory _root_.Topology
open Langlands.GeneralLinear Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal

/-- For a finite combination of tensors, replace the testing functionals by
the detected functionals one coordinate at a time. -/
private theorem sum_prod_zero_of_factor_detection
    {ι τ : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)]
    (s : Finset τ) (c : τ → ℂ) (f : τ → ∀ i, V i)
    (T : ∀ i, Set (V i →ₗ[ℂ] ℂ)) (O : ∀ i, V i →ₗ[ℂ] ℂ)
    (hT : ∀ (t : ∀ i, V i →ₗ[ℂ] ℂ), (∀ i, t i ∈ T i) →
      ∑ j ∈ s, c j * ∏ i, t i (f j i) = 0)
    (hO : ∀ i (v : V i), (∀ t ∈ T i, t v = 0) → O i v = 0) :
    ∑ j ∈ s, c j * ∏ i, O i (f j i) = 0 := by
  classical
  have hmix (J : Finset ι) :
      ∀ (t : ∀ i, V i →ₗ[ℂ] ℂ), (∀ i ∈ J, t i = O i) →
        (∀ i ∉ J, t i ∈ T i) → ∑ j ∈ s, c j * ∏ i, t i (f j i) = 0 := by
    induction J using Finset.induction_on with
    | empty =>
      intro t _ ht
      exact hT t fun i => ht i (Finset.notMem_empty i)
    | @insert i J hi ih =>
      intro t hJ ht
      let v : V i := ∑ j ∈ s, (c j * ∏ k ∈ Finset.univ.erase i, t k (f j k)) • f j i
      have heval (a : V i →ₗ[ℂ] ℂ) :
          a v = ∑ j ∈ s, c j * ∏ k, Function.update t i a k (f j k) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, mul_assoc,
          ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
        congr 2
        exact Finset.prod_congr rfl fun k hk => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      have hz (a : V i →ₗ[ℂ] ℂ) (ha : a ∈ T i) : a v = 0 := by
        rw [heval]
        apply ih
        · intro k hk
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
          exact hJ k (Finset.mem_insert_of_mem hk)
        · intro k hk
          by_cases hki : k = i
          · subst k
            simpa only [Function.update_self] using ha
          · rw [Function.update_of_ne hki]
            exact ht k (by simpa only [Finset.mem_insert, not_or, hki, false_or] using hk)
      have hvi := hO i v hz
      rw [← hJ i (Finset.mem_insert_self i J), heval, Function.update_eq_self] at hvi
      exact hvi
  exact hmix Finset.univ O (fun _ _ => rfl) (fun i hi => (hi (Finset.mem_univ i)).elim)

section OrbitalLinearMap

variable {G : Type*} [Group G] [TopologicalSpace G] (θ : G →* G) (d : G)

/-- Pull a test function back along the twisted orbit map. -/
private def orbitPullback :
    SchwartzBruhat G →ₗ[ℂ] (LeftQuotient (twistedCentralizer θ d) → ℂ) where
  toFun f := twistedOrbitFunction θ d ⇑f
  map_add' f g := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  map_smul' a f := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl

/-- Integrable orbital pullbacks define a linear functional on test functions. -/
private def orbitalTestIntegral [MeasurableSpace (LeftQuotient (twistedCentralizer θ d))]
    (ν : Measure (LeftQuotient (twistedCentralizer θ d)))
    (h : ∀ f, Integrable (orbitPullback θ d f) ν) : SchwartzBruhat G →ₗ[ℂ] ℂ where
  toFun f := twistedOrbitalIntegral θ d ν ⇑f
  map_add' f g := by
    change (∫ q, orbitPullback θ d (f + g) q ∂ν) = _
    rw [map_add]
    exact integral_add (h f) (h g)
  map_smul' a f := by
    change (∫ q, orbitPullback θ d (a • f) q ∂ν) = _
    rw [map_smul]
    exact integral_const_mul a _

end OrbitalLinearMap

section Detection

variable {ι : Type*} [Fintype ι] {X : ι → Type*}
  [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]

/-- The finite product implication, expressed using the linear functionals on
the factors and the corresponding products of tests. -/
private theorem piTensor_zero_of_factor_detection
    (ψ : SchwartzBruhat (∀ i, X i))
    (T : ∀ i, Set (SchwartzBruhat (X i) →ₗ[ℂ] ℂ))
    (O : ∀ i, SchwartzBruhat (X i) →ₗ[ℂ] ℂ)
    (L : SchwartzBruhat (∀ i, X i) →ₗ[ℂ] ℂ)
    (hL : ∀ f, L (SchwartzBruhat.piTensor f) = ∏ i, O i (f i))
    (hT : ∀ t : ∀ i, SchwartzBruhat (X i) →ₗ[ℂ] ℂ, (∀ i, t i ∈ T i) →
      ∃ M : SchwartzBruhat (∀ i, X i) →ₗ[ℂ] ℂ, M ψ = 0 ∧
        ∀ f, M (SchwartzBruhat.piTensor f) = ∏ i, t i (f i))
    (hO : ∀ i (f : SchwartzBruhat (X i)), (∀ t ∈ T i, t f = 0) → O i f = 0) :
    L ψ = 0 := by
  classical
  have hspan : ψ ∈ Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor (X := X))) := by
    rw [SchwartzBruhat.span_piTensor]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  have heval (M : SchwartzBruhat (∀ i, X i) →ₗ[ℂ] ℂ) :
      M ψ = ∑ f ∈ c.support, c f * M (SchwartzBruhat.piTensor f) := by
    rw [← hc, map_finsuppSum, Finsupp.sum]
    simp only [map_smul, smul_eq_mul]
  rw [heval]
  simp only [hL]
  apply sum_prod_zero_of_factor_detection c.support c id T O _ hO
  intro t ht
  obtain ⟨M, hM, hprod⟩ := hT t ht
  rw [heval] at hM
  simpa only [id_eq, hprod] using hM

end Detection

section HaarScaling

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] [AddCommGroup V] [Module ℂ V]

/-- A rescaling of Haar measure scales a twisted trace by the same scalar. -/
private theorem twistedTrace_nnreal_smul (μ : Measure G) [μ.IsHaarMeasure]
    (a : ℝ≥0) (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (A : Module.End ℂ V) (f : SchwartzBruhat G) :
    twistedDistribution (a • μ) ρ hρ A f = ((a : ℝ) : ℂ) * twistedDistribution μ ρ hρ A f := by
  rw [← smul_eq_mul, ← LinearMap.smul_apply, ← twistedDistribution_smul,
    twistedDistribution_apply, twistedDistribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  ext x
  change Hecke.integratedAction (a • μ) ρ hρ.1 f (A x) =
    Hecke.integratedAction μ ρ hρ.1 f (((a : ℝ) : ℂ) • A x)
  rw [Langlands.Renard.CompactRepresentation.integratedAction_nnreal_smul_measure, map_smul]

end HaarScaling

section DensityAt

universe u v uW

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Twisted tempered orbital density on `GL_n(E)` for fixed `F`, `E`, `σ`, `l` and `n`: the
assertion of `TwistedTemperedOrbitalDensityStatement` for this data. For every Haar measure
`μ` on `GL_n(E)` and every Schwartz–Bruhat function `φ` whose twisted traces vanish on all
irreducible admissible tempered representations (carriers in `Type uW`) and all
σ-intertwiners, the σ-orbital integrals of `φ` vanish at every σ-regular element for all
compatible measures. -/
def TwistedTemperedOrbitalDensityAt (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (E : Type v) [Field E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
    (l n : ℕ) (hE : IsCyclicAlgebra σ l) : Prop :=
  haveI : Module.Finite F E := hE.1
  haveI := generalLinear_t2Space_of_finite F E n
  haveI := generalLinear_locallyCompactSpace_of_finite F E n
  haveI := generalLinear_totallyDisconnectedSpace_of_finite F E n
  letI : MeasurableSpace (GeneralLinear n E) := borel _
  haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  ∀ (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
    (φ : SchwartzBruhat (GeneralLinear n E)),
    (∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear n E) W) (hπ : IsAdmissible π),
      π.IsIrreducible → IsTemperedRep π →
        ∀ A : SigmaIntertwiner σ n π, twistedDistribution μ π hπ A.toLinearMap φ = 0) →
    ∀ δ : GeneralLinear n E, IsSigmaRegular σ l δ →
      ∀ (μδ : Measure (sigmaCentralizer σ n δ)) [μδ.IsHaarMeasure] [μδ.IsMulRightInvariant]
        (νδ : Measure (LeftQuotient (sigmaCentralizer σ n δ))),
        IsCompatible (sigmaCentralizer σ n δ) μ μδ νδ →
          sigmaOrbitalIntegral σ n δ νδ (φ : GeneralLinear n E → ℂ) = 0

/-- `TwistedTemperedOrbitalDensityStatement` is density on `GL_n(E)` for all data with
`0 < n`. -/
theorem twistedTemperedOrbitalDensityStatement_iff :
    TwistedTemperedOrbitalDensityStatement.{u, v, uW} ↔
      ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
        [IsNonarchimedeanLocalField F] [CharZero F] (E : Type v) [Field E] [Algebra F E]
        [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
        (l n : ℕ) (hE : IsCyclicAlgebra σ l), 0 < n →
          TwistedTemperedOrbitalDensityAt.{u, v, uW} F E σ l n hE :=
  Iff.rfl

end DensityAt

section Levi

universe u v uW

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology F E]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem leviTwistedTemperedOrbitalDensity_borel
    [ValuativeRel E] [IsNonarchimedeanLocalField E]
    (σ : E ≃ₐ[F] E) (l n : ℕ) (hE : IsCyclicAlgebra σ l) (B : BlockShape n)
    (density : ∀ i, TwistedTemperedOrbitalDensityAt.{u,v,uW} F E σ l (B.size i) hE)
    [m : MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)] :
    ∀ (μM : Measure (B.Levi E)) [μM.IsHaarMeasure] (ψ : SchwartzBruhat (B.Levi E)),
      (∀ (W : Fin B.length → Type uW) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
        (P : ∀ i, Representation ℂ (GeneralLinear (B.size i) E) (W i))
        (hP : ∀ i, IsAdmissible (P i)), (∀ i, (P i).IsIrreducible) →
        (∀ i, IsTemperedRep (P i)) → ∀ A : ∀ i, SigmaIntertwiner σ (B.size i) (P i),
          twistedDistribution μM (B.blockTensor P) (FiniteTensor.isAdmissible_external P hP)
            (leviTensorIntertwiner σ B A).toLinearMap ψ = 0) →
      ∀ d : B.Levi E, (∀ i, IsSigmaRegular σ l (d i)) →
        ∀ (μH : Measure (twistedCentralizer (leviAut σ B) d))
          [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
          (νM : Measure (LeftQuotient (twistedCentralizer (leviAut σ B) d))),
          IsCompatible _ μM μH νM → twistedOrbitalIntegral (leviAut σ B) d νM ⇑ψ = 0 := by
  classical
  let H (i : Fin B.length) := GeneralLinear (B.size i) E
  let (i : Fin B.length) : MeasurableSpace (H i) := borel _
  have (i : Fin B.length) : BorelSpace (H i) := ⟨rfl⟩
  have hm : m = (MeasurableSpace.pi : MeasurableSpace (∀ i, H i)) :=
    BorelSpace.measurable_eq.trans (Pi.borelSpace (X := H)).measurable_eq.symm
  subst m
  intro μM _
  let μi (i : Fin B.length) : Measure (H i) := Measure.haar
  have (i : Fin B.length) : (μi i).IsHaarMeasure := inferInstance
  have (i : Fin B.length) : (μi i).IsMulRightInvariant :=
    generalLinear_isMulRightInvariant E _ (μi i)
  let μP : Measure (B.Levi E) := Measure.pi μi
  have : μP.IsHaarMeasure := Measure.pi.isHaarMeasure μi
  have : μP.IsMulRightInvariant := Measure.pi.isMulRightInvariant μi
  obtain ⟨a, ha, hμ⟩ : ∃ a : ℝ≥0, a ≠ 0 ∧ μM = a • μP :=
    ⟨Measure.haarScalarFactor μM μP, (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne',
      Measure.isMulLeftInvariant_eq_smul μM μP⟩
  subst μM
  intro ψ htrace d hd μH hμHaar hμHright νM hνM
  have : T2Space E := LocalFieldTopology.t2Space E
  choose γ hassoc hreg using hd
  let θi (i : Fin B.length) : H i →* H i := (entrywiseAut σ (B.size i)).toMonoidHom
  let θ : B.Levi E →* B.Levi E := (leviAut σ B).toMonoidHom
  let Ci (i : Fin B.length) := sigmaCentralizer σ (B.size i) (d i)
  let C := twistedCentralizer (leviAut σ B) d
  have hθi (i : Fin B.length) : Continuous (θi i) :=
    SigmaLiftCharacterIdentity.continuous_entrywiseAut σ
  have hθ : Continuous θ :=
    continuous_pi fun i => (hθi i).comp (continuous_apply i)
  have hC : IsClosed (C : Set (B.Levi E)) := isClosed_twistedCentralizer θ hθ d
  have hCi (i : Fin B.length) : IsClosed (Ci i : Set (H i)) :=
    isClosed_twistedCentralizer (θi i) (hθi i) (d i)
  have : LocallyCompactSpace C := hC.locallyCompactSpace
  have : SecondCountableTopology C := IsEmbedding.subtypeVal.secondCountableTopology
  have (i : Fin B.length) : LocallyCompactSpace (Ci i) := (hCi i).locallyCompactSpace
  have (i : Fin B.length) : SecondCountableTopology (Ci i) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have hchoices (i : Fin B.length) :
      ∃ (κ : Measure (Ci i)) (_ : κ.IsHaarMeasure) (_ : κ.IsMulRightInvariant)
        (ν : Measure (LeftQuotient (Ci i))), IsCompatible (Ci i) (μi i) κ ν := by
    let : MeasurableSpace (GeneralLinear (B.size i) F) := borel _
    have : BorelSpace (GeneralLinear (B.size i) F) := ⟨rfl⟩
    have hex := orbitalMeasureExistence F E σ l (B.size i) hE Measure.haar (μi i)
    obtain ⟨μγ, hμγ, hright⟩ := (hex.1 (γ i) (hreg i)).1
    obtain ⟨κ, hk, hkr, _, ν, hν⟩ := hex.2 (d i) (γ i) (hassoc i) (hreg i) μγ
    exact ⟨κ, hk, hkr, ν, hν⟩
  choose μCi hμCi hrightCi νi hνi using hchoices
  have (i : Fin B.length) : (μCi i).IsHaarMeasure := hμCi i
  have (i : Fin B.length) : (μCi i).IsMulRightInvariant := hrightCi i
  have hnorm (i : Fin B.length) : IsRegularSemisimple (cyclicNorm σ l (d i)) := by
    obtain ⟨x, hx⟩ := hassoc i
    apply (isRegularSemisimple_conj_iff x _).mp
    rw [hx]
    exact (hreg i).baseChange
  have hint (i : Fin B.length) (f : SchwartzBruhat (H i)) :
      Integrable (orbitPullback (θi i) (d i) f) (νi i) := by
    have : IsFiniteMeasureOnCompacts (νi i) := (hνi i).regular.toIsFiniteMeasureOnCompacts
    have ⟨hf, hc⟩ : Continuous (orbitPullback (θi i) (d i) f) ∧
        HasCompactSupport (orbitPullback (θi i) (d i) f) :=
      continuous_hasCompactSupport_cyclicTwistedOrbitFunction hE (d i) ⇑f
        (hnorm i) f.continuous f.hasCompactSupport
    exact hf.integrable_of_hasCompactSupport hc
  have hCpi : C = Subgroup.pi Set.univ Ci := by
    ext x
    simp only [C, Ci, Subgroup.mem_pi, mem_twistedCentralizer, Set.mem_univ, true_implies,
      funext_iff, Pi.mul_apply, Pi.inv_apply]
    rfl
  let e : C ≃ₜ* ∀ i, Ci i :=
    (subgroupContinuousMulEquiv (ContinuousMulEquiv.refl (B.Levi E)) C
      (Subgroup.pi Set.univ Ci) (fun _ => by rw [hCpi]; rfl)).trans (piSubgroupHomeomorph Ci)
  let μCP : Measure C := Measure.map e.symm (Measure.pi μCi)
  have hμCPHaar : μCP.IsHaarMeasure := e.symm.isHaarMeasure_map _
  have hμCPright : μCP.IsMulRightInvariant := isMulRightInvariant_map e.symm _
  have hμCP : μCP.map Subtype.val = Measure.pi (fun i => (μCi i).map Subtype.val) := by
    have (i : Fin B.length) : SigmaFinite ((μCi i).map (Subtype.val : Ci i → H i)) :=
      (hCi i).isClosedEmbedding_subtypeVal.measurableEmbedding.sigmaFinite_map
    have he : Measurable (e.symm : (∀ i, Ci i) → C) := e.symm.continuous.measurable
    rw [show μCP = Measure.map e.symm (Measure.pi μCi) from rfl,
      Measure.map_map measurable_subtype_coe he]
    exact Measure.pi_map_pi (fun _ => measurable_subtype_coe.aemeasurable)
  have : μP.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : μCP.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨νP, hνP⟩ := compatibleMeasureExists C hC μP μCP
  have htensor (f : ∀ i, SchwartzBruhat (H i)) :
      Integrable (orbitPullback θ d (SchwartzBruhat.piTensor f)) νP ∧
      twistedOrbitalIntegral θ d νP ⇑(SchwartzBruhat.piTensor f) =
        ∏ i, twistedOrbitalIntegral (θi i) (d i) (νi i) ⇑(f i) := by
    change Integrable (twistedOrbitFunction θ d ⇑(SchwartzBruhat.piTensor f)) νP ∧ _
    rw [show (⇑(SchwartzBruhat.piTensor f) : B.Levi E → ℂ) = fun x => ∏ i, f i (x i) from
      funext (SchwartzBruhat.piTensor_apply f)]
    exact @piTwistedOrbitalIntegral (Fin B.length) inferInstance H
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance μi inferInstance θi θ hθi (fun _ _ => rfl) d
      (fun i => leftQuotientMeasurableSpace (Ci i)) (fun i => leftQuotient_borelSpace (Ci i))
      (leftQuotientMeasurableSpace C) (leftQuotient_borelSpace C)
      μCi hrightCi (fun i => (hμCi i).toIsFiniteMeasureOnCompacts)
      (fun i => (hμCi i).toIsOpenPosMeasure)
      μCP hμCPright hμCPHaar.toIsFiniteMeasureOnCompacts hμCPHaar.toIsOpenPosMeasure
      νi νP hνi hνP hμCP (fun i => ⇑(f i)) (fun i => (f i).continuous) (fun i => hint i (f i))
  have hintP (f : SchwartzBruhat (B.Levi E)) : Integrable (orbitPullback θ d f) νP := by
    let S : Submodule ℂ (SchwartzBruhat (B.Levi E)) :=
      { carrier := {f | Integrable (orbitPullback θ d f) νP}
        zero_mem' := by simp
        add_mem' := by
          intro f g hf hg
          change Integrable (orbitPullback θ d (f + g)) νP
          rw [map_add]
          exact hf.add hg
        smul_mem' := by
          intro c f hf
          change Integrable (orbitPullback θ d (c • f)) νP
          rw [map_smul]
          exact hf.smul c }
    have hS : Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor (X := H))) ≤ S :=
      Submodule.span_le.mpr (fun _ ⟨g, hg⟩ => hg ▸ (htensor g).1)
    rw [SchwartzBruhat.span_piTensor] at hS
    exact hS Submodule.mem_top
  let T (i : Fin B.length) : Set (SchwartzBruhat (H i) →ₗ[ℂ] ℂ) := {t |
    ∃ (W : Type uW) (iAdd : AddCommGroup W),
      letI := iAdd
      ∃ (iMod : Module ℂ W),
        letI := iMod
        ∃ (P : Representation ℂ (H i) W) (hP : IsAdmissible P)
          (A : SigmaIntertwiner σ (B.size i) P),
          P.IsIrreducible ∧ IsTemperedRep P ∧ t = twistedDistribution (μi i) P hP A.toLinearMap}
  have hz : twistedOrbitalIntegral θ d νP ⇑ψ = 0 := by
    apply piTensor_zero_of_factor_detection ψ T
      (fun i => orbitalTestIntegral (θi i) (d i) (νi i) (hint i))
      (orbitalTestIntegral θ d νP hintP)
    · exact fun f => (htensor f).2
    · intro t ht
      choose W iAdd iMod P hP A hirr htemp heq using ht
      let : ∀ i, AddCommGroup (W i) := iAdd
      let : ∀ i, Module ℂ (W i) := iMod
      let L := twistedDistribution μP (B.blockTensor P) (FiniteTensor.isAdmissible_external P hP)
        (leviTensorIntertwiner σ B A).toLinearMap
      refine ⟨L, ?_, ?_⟩
      · have h := htrace W P hP hirr htemp A
        rw [twistedTrace_nnreal_smul] at h
        have ha' : ((a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha
        exact (mul_eq_zero.mp h).resolve_left ha'
      · intro f
        have hA : (leviTensorIntertwiner σ B A).toLinearMap =
            PiTensorProduct.map (fun i => (A i).toLinearMap) := by
          apply PiTensorProduct.ext
          apply MultilinearMap.ext
          intro w
          exact (leviTensorIntertwiner_tprod σ B A w).trans (PiTensorProduct.map_tprod _ _).symm
        simp only [heq, L, hA]
        exact twistedDistribution_external_piTensor μi P hP (fun i => (A i).toLinearMap) f
    · intro i f hf
      have : Measure.IsHaarMeasure (G := sigmaCentralizer σ (B.size i) (d i)) (μCi i) := hμCi i
      have : Measure.IsMulRightInvariant (G := sigmaCentralizer σ (B.size i) (d i)) (μCi i) :=
        hrightCi i
      exact density i (μi i) f
        (fun W _ _ P hP hirr htemp A => hf _ ⟨W, inferInstance, inferInstance, P, hP, A,
          hirr, htemp, rfl⟩) (d i) ⟨γ i, hassoc i, hreg i⟩ (μCi i) (νi i) (hνi i)
  have : Measure.IsHaarMeasure (G := C) μH := hμHaar
  have : Measure.IsMulRightInvariant (G := C) μH := hμHright
  obtain ⟨b, hb, hμH⟩ := exists_eq_smul_of_isMulRightInvariant (G := C) μCP μH
  have hν := hνP.smul_eq_smul hC hνM rfl hμH
  let L (ν : Measure (LeftQuotient C)) := twistedOrbitalIntegral (leviAut σ B) d ν ⇑ψ
  have hL (c : ℝ≥0) (ν : Measure (LeftQuotient C)) : L (c • ν) = c • L ν :=
    integral_smul_nnreal_measure _ c
  have hz' : L νP = 0 := hz
  change L νM = 0
  have h : b • L νM = 0 := calc
    b • L νM = L (b • νM) := (hL b νM).symm
    _ = L (a • νP) := congrArg L hν
    _ = 0 := by rw [hL, hz', smul_zero]
  exact (smul_eq_zero.mp h).resolve_left hb

/-- Twisted tempered orbital density on each block `GL_{n_i}(E)` implies the corresponding
vanishing criterion on the standard Levi `∏ GL_{n_i}(E)`. The representations used to test
the Levi are tensor products of the irreducible tempered block factors. -/
theorem leviTwistedTemperedOrbitalDensity_of_blocks
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v) [Field E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ)
    (hE : IsCyclicAlgebra σ l) (B : BlockShape n)
    (density : ∀ i, TwistedTemperedOrbitalDensityAt.{u,v,uW} F E σ l (B.size i) hE) :
    letI : FiniteDimensional F E := hE.1
    letI := LocalField.FiniteExtension.valuativeRel F E
    letI := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
    letI : MeasurableSpace (B.Levi E) := borel _
    haveI : BorelSpace (B.Levi E) := ⟨rfl⟩
    ∀ (μM : Measure (B.Levi E)) [μM.IsHaarMeasure] (ψ : SchwartzBruhat (B.Levi E)),
      (∀ (W : Fin B.length → Type uW) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
        (P : ∀ i, Representation ℂ (GeneralLinear (B.size i) E) (W i))
        (hP : ∀ i, IsAdmissible (P i)), (∀ i, (P i).IsIrreducible) →
        (∀ i, IsTemperedRep (P i)) → ∀ A : ∀ i, SigmaIntertwiner σ (B.size i) (P i),
          twistedDistribution μM (B.blockTensor P) (FiniteTensor.isAdmissible_external P hP)
            (leviTensorIntertwiner σ B A).toLinearMap ψ = 0) →
      ∀ d : B.Levi E, (∀ i, IsSigmaRegular σ l (d i)) →
        ∀ (μH : Measure (twistedCentralizer (leviAut σ B) d))
          [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
          (νM : Measure (LeftQuotient (twistedCentralizer (leviAut σ B) d))),
          IsCompatible _ μM μH νM → twistedOrbitalIntegral (leviAut σ B) d νM ⇑ψ = 0 := by
  let : FiniteDimensional F E := hE.1
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  let : MeasurableSpace (B.Levi E) := borel _
  have : BorelSpace (B.Levi E) := ⟨rfl⟩
  exact leviTwistedTemperedOrbitalDensity_borel σ l n hE B density

/-- Twisted tempered orbital density on `GL_n` implies the corresponding
vanishing criterion on a finite standard Levi. The representations used to
test the Levi are tensor products of the irreducible tempered block factors. -/
theorem leviTwistedTemperedOrbitalDensity
    (density : TwistedTemperedOrbitalDensityStatement.{u,v,uW}) :
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [CharZero F] (E : Type v) [Field E] [Algebra F E] [TopologicalSpace E]
      [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ)
      (hE : IsCyclicAlgebra σ l) (B : BlockShape n),
      letI : FiniteDimensional F E := hE.1
      letI := LocalField.FiniteExtension.valuativeRel F E
      letI := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
      letI : MeasurableSpace (B.Levi E) := borel _
      haveI : BorelSpace (B.Levi E) := ⟨rfl⟩
      ∀ (μM : Measure (B.Levi E)) [μM.IsHaarMeasure] (ψ : SchwartzBruhat (B.Levi E)),
        (∀ (W : Fin B.length → Type uW) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
          (P : ∀ i, Representation ℂ (GeneralLinear (B.size i) E) (W i))
          (hP : ∀ i, IsAdmissible (P i)), (∀ i, (P i).IsIrreducible) →
          (∀ i, IsTemperedRep (P i)) → ∀ A : ∀ i, SigmaIntertwiner σ (B.size i) (P i),
            twistedDistribution μM (B.blockTensor P) (FiniteTensor.isAdmissible_external P hP)
              (leviTensorIntertwiner σ B A).toLinearMap ψ = 0) →
        ∀ d : B.Levi E, (∀ i, IsSigmaRegular σ l (d i)) →
          ∀ (μH : Measure (twistedCentralizer (leviAut σ B) d))
            [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
            (νM : Measure (LeftQuotient (twistedCentralizer (leviAut σ B) d))),
            IsCompatible _ μM μH νM → twistedOrbitalIntegral (leviAut σ B) d νM ⇑ψ = 0 :=
  fun F _ _ _ _ _ E _ _ _ _ _ σ l n hE B =>
    leviTwistedTemperedOrbitalDensity_of_blocks F E σ l n hE B
      fun i => density F E σ l (B.size i) hE (B.positive i)

end Levi

end Langlands.BaseChange
