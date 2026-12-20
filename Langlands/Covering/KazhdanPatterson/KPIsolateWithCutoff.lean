import Langlands.TraceFormula.GeneralLinearBaseChangeRationalData
import Langlands.Covering.KazhdanPatterson.KPFiniteOrbitIsolation
import Langlands.Covering.KazhdanPatterson.KPEllipticTraceTest
import Langlands.TraceFormula.CyclicInductionLocalMatching
import Langlands.VirtualRepresentation.Supercuspidal.FieldTransport

/-! # Isolating a rational orbit with a prescribed class of finite tests -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped Classical ComplexOrder
namespace Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.JacquetLanglands Langlands.HarmonicAnalysis
open GlobalizationTensor
attribute [local instance] globalTestIsAffine globalTestSmooth
open Langlands.KazhdanPatterson EllipticTrace Langlands.GeneralLinear Langlands.BaseChange
  Langlands.QuotientIntegration
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section Local
variable {K : Type} [Field K] [NumberField K] {m : ℕ} (w : FinitePlace K)

/-- A local condition that permits arbitrarily small cutoffs at elliptic elements. -/
def KPAdmitsEllipticCutoffs (Q : SchwartzBruhat (FiniteLocalGL K m w) → Prop) : Prop :=
  ∀ x : FiniteLocalGL K m w, IsRegularElliptic x →
    ∀ U ∈ 𝓝 x, ∃ φ : SchwartzBruhat (FiniteLocalGL K m w),
      Q φ ∧ KPMatrixOrbitalNonvanishing w φ x ∧ tsupport (φ : FiniteLocalGL K m w → ℂ) ⊆ U

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ) (e : FiniteCompletion K w ≃+* F) (he : Continuous e) (he' : Continuous e.symm)

def KPPowerCutoff (n : ℕ) (e : FiniteCompletion K w ≃+* F) (he : Continuous e) (he' : Continuous e.symm) (φ : SchwartzBruhat (FiniteLocalGL K (m+1) w)) : Prop :=
  ∃ f : SchwartzBruhat (GeneralLinear (m+1) F), IsTranslatedPower n f ∧
    φ = Hecke.TestFunction.pullback (fieldEquiv (m+1) e he he').toHomeomorph f

#check KPPowerCutoff

theorem kpPowerCutoffs [CharZero F] [NeZero n] :
    KPAdmitsEllipticCutoffs w (KPPowerCutoff (m := m) w n e he he') := by
  let : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
  have : IsNonarchimedeanLocalField (w.adicCompletion K) := (CompletionPadic.topologicalData w).localField
  let E := fieldEquiv (m+1) e he he'
  intro x hx U hU
  have hx' : IsRegularElliptic (E x) := by
    apply isRegularElliptic_of_map (m+1) e.symm.toRingHom
    change IsRegularElliptic (E.symm (E x))
    rwa [E.symm_apply_apply]
  have hV : E.symm ⁻¹' U ∈ 𝓝 (E x) := E.symm.continuous.continuousAt (by
    change U ∈ 𝓝 (E.symm (E x))
    rwa [E.symm_apply_apply])
  obtain ⟨f,hf,hs,ho⟩ := kpEllipticTraceTest F m n (NeZero.ne n) (E x) hx' _ hV
  refine ⟨Hecke.TestFunction.pullback E.toHomeomorph f,⟨f,hf,rfl⟩,?_,?_⟩
  · let : MeasurableSpace (GeneralLinear (m+1) F) := borel _
    have : BorelSpace (GeneralLinear (m+1) F) := ⟨rfl⟩
    let : MeasurableSpace (FiniteLocalGL K (m+1) w) := borel _
    have : BorelSpace (FiniteLocalGL K (m+1) w) := ⟨rfl⟩
    intro μ _ μx _ _ ν hν
    let Q := WeightedOrbitalEquiv.centralizerEquiv E x
    have := E.isHaarMeasure_map μ
    have := Q.isHaarMeasure_map μx
    have := isMulRightInvariant_map Q μx
    have hc := WeightedOrbitalEquiv.isCompatible_map E x μ μx ν hν
    change orbitalIntegral x ν (⇑f ∘ E) ≠ 0
    rw [← orbitalIntegral_map_quotientEquiv E x ν f]
    exact (ho (μ.map E) (μx.map Q) _ hc).ne'
  · rw [Hecke.TestFunction.tsupport_eq_support]
    intro g hg
    have hh : E.symm (E g) ∈ U := hs (subset_tsupport (f : GeneralLinear (m+1) F → ℂ)
      (show E g ∈ Function.support f from hg))
    rwa [E.symm_apply_apply] at hh

end Local
open scoped CategoryTheory.MonObj
set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
def KPIsolateWithCutoffStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ GLₙ)
    (_hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type) [Fintype I] (_e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (S : Finset (FinitePlace K)) (Φ : ∀ v, SchwartzBruhat (FiniteLocalGL K n v))
    (a : ArchimedeanGL.SmoothCompactKernel K n) (v : FinitePlace K), v ∈ S →
    ∀ Q : SchwartzBruhat (FiniteLocalGL K n v) → Prop, KPAdmitsEllipticCutoffs v Q →
    ∀ (q₀ : RationalGroupPoints K GLₙ),
    let x := Matrix.GeneralLinearGroup.map (algebraMap K (FiniteCompletion K v))
      (GeneralLinearGroupPoints.rationalEquiv K n q₀)
    IsRegularElliptic x → ∀ V : Set (FiniteLocalGL K n v), IsOpen V → x ∈ V →
    ∃ F : ∀ w, SchwartzBruhat (FiniteLocalGL K n w),
      (∀ w, w ≠ v → F w = Φ w) ∧ Q (F v) ∧ KPMatrixOrbitalNonvanishing v (F v) x ∧
      (∀ g ∈ tsupport (F v : FiniteLocalGL K n v → ℂ), g ∈ V ∧ IsRegularElliptic g) ∧
      ∀ ρ : Measure (intrinsicSubgroup K T), ∀ q : rationalNormOneSubgroup K GLₙ,
        (∃ y : normOneSubgroup K GLₙ,
          normOnePositiveAverage K GLₙ T i ρ (fullTest K n S F a) (y⁻¹ * q.val * y) ≠ 0) →
        IsTwistedConjugate (rationalNormOneSubgroup K GLₙ) (MonoidHom.id (normOneSubgroup K GLₙ))
          q.val (rationalNormOne K GLₙ q₀)

theorem kpIsolateWithCutoff : KPIsolateWithCutoffStatement := by
  intro K _ _ n T i hi _ I _ e S Φ a v hv Q hQ q₀ x hx V hV hVx
  let : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion K) := (CompletionPadic.topologicalData v).localField
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  obtain ⟨B,hBc,hBo,hBx,hB⟩ := exists_isCompact_isClopen_mem_subset
    (hV.inter (BaseChange.isOpen_regularElliptic (v.adicCompletion K) n)) (x := x) ⟨hVx,hx⟩
  let E := GeneralLinearGroupPoints.adelicHomeomorph K n
  let F₀ := Function.update Φ v (Hecke.TestFunction.characteristic hBo hBc)
  let f₀ := fullTest K n S F₀ a
  have hfc : HasCompactSupport f₀ :=
    (CompactSmoothAdelicGLTest.hasCompactSupport K n
      (CompactSmoothAdelicGLTest.tensor K n a (finiteTest K n S F₀))).comp_homeomorph E.toHomeomorph
  obtain ⟨C,hCc,hcoord,havg⟩ := positiveAverageOrbitSupport K GLₙ T i hi I e _ hfc
  have he (y z : AdelicGroupPoints K GLₙ)
      (h : ∀ w : FinitePlace K, atPlace K GLₙ (.inr w) y = atPlace K GLₙ (.inr w) z) :
      finiteComponent K n v (E z) = finiteComponent K n v (E y) := by
    rw [finiteComponent_adelicHomeomorph,finiteComponent_adelicHomeomorph,h v]
  have hEll (z : normOneSubgroup K GLₙ) (hz : z ∈ C) : IsRegularElliptic (finiteComponent K n v (E z)) := by
    obtain ⟨y,hy,hyz⟩ := hcoord z hz
    rw [he y z hyz]
    have hsub : tsupport f₀ ⊆ E ⁻¹' tsupport (adelicTestTensor K n a (finiteTest K n S F₀)) :=
      closure_minimal (fun _ h => subset_tsupport _ h) ((isClosed_tsupport _).preimage E.continuous)
    have h := finiteComponent_mem_tsupport K n S F₀ a v hv (E y) (hsub hy)
    rw [show F₀ v = _ from Function.update_self _ _ _] at h
    exact (hB (tsupport_characteristic_subset hBo hBc h)).2
  obtain ⟨U,_,hUo,hUx,hUB,hiso⟩ := ordinaryOrbitIsolation K n v C hCc hEll q₀
    (isRegularSemisimple_of_map _ hx.isRegularSemisimple) B hBo.isOpen hBx
  obtain ⟨φ,hφ,hne,hφU⟩ := hQ x hx U (hUo.isOpen.mem_nhds hUx)
  let F := Function.update Φ v φ
  have hF : F v = φ := Function.update_self _ _ _
  refine ⟨F,fun w hw => Function.update_of_ne hw _ _,hF.symm ▸ hφ,by rw [hF]; exact hne,
    ?_,fun ρ => ?_⟩
  · rw [hF]
    exact fun _ h => hB (hUB (hφU h))
  have hval (y : AdelicGroupPoints K GLₙ) (hy : fullTest K n S F a y ≠ 0) :
      y ∈ tsupport f₀ ∧ finiteComponent K n v (E y) ∈ U := by
    change adelicTestTensor K n a (finiteTest K n S F) (E y) ≠ 0 at hy
    rw [adelicTestTensor_finiteTest] at hy
    obtain ⟨hk,hrest⟩ := mul_ne_zero_iff.mp hy
    obtain ⟨hprod,haway⟩ := mul_ne_zero_iff.mp hrest
    rw [Finset.prod_ne_zero_iff] at hprod
    have hm : F v (finiteComponent K n v (E y)) ≠ 0 := hprod ⟨v,hv⟩ (Finset.mem_univ _)
    rw [hF] at hm
    have hu := hφU (subset_tsupport _ (show _ ∈ Function.support φ from hm))
    refine ⟨subset_tsupport f₀ ?_,hu⟩
    change adelicTestTensor K n a (finiteTest K n S F₀) (E y) ≠ 0
    rw [adelicTestTensor_finiteTest]
    refine mul_ne_zero hk (mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) haway)
    rintro ⟨w,hw⟩ h
    change F₀ w _ ≠ 0
    by_cases hwv : w = v
    · subst w
      rw [show F₀ v = _ from Function.update_self _ _ _,characteristic_ne_zero_iff]
      exact hUB hu
    · have hh : F w _ ≠ 0 := hprod ⟨w,hw⟩ h
      simpa only [F₀,F,Function.update_of_ne hwv] using hh
  have h := (havg ρ (fullTest K n S F a) (fun y hy => (hval y hy).1)).1
  refine hiso _ (fun z hz => (h z hz).1) ?_
  intro z hz
  obtain ⟨_,y,hy,hyz⟩ := h z hz
  change finiteComponent K n v (E z) ∈ U
  rw [he y z hyz]
  exact (hval y hy).2

#check KPIsolateWithCutoffStatement
end Langlands.TraceFormula
