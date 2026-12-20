import Langlands.Covering.KazhdanPatterson.KPGlobalTensorTrace
import Langlands.BaseChange.OrbitalIntegralPositivity

/-! # Isolating a rational class while keeping the infinite kernel fixed -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj Classical ComplexOrder
namespace Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.JacquetLanglands Langlands.HarmonicAnalysis
open GlobalizationTensor
attribute [local instance] globalTestIsAffine globalTestSmooth
set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

private theorem orbital_characteristic {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : FinitePlace K) {g : FiniteLocalGL K n v} (hg : IsRegularElliptic g)
    {U : Set (FiniteLocalGL K n v)} (ho : IsClopen U) (hc : IsCompact U) (hu : g ∈ U) :
    KPMatrixOrbitalNonvanishing v (Hecke.TestFunction.characteristic ho hc) g := by
  let : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion K) := (CompletionPadic.topologicalData v).localField
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  intro μF hμF μg _ _ ν hν
  apply (BaseChange.orbitalIntegralPositivity (v.adicCompletion K) n μF hμF
    (Hecke.TestFunction.characteristic ho hc) g hg.isRegularSemisimple ?_ ?_ μg ν hν).ne'
  · intro x
    rw [Hecke.TestFunction.characteristic_apply]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · rw [characteristic_eq_one ho hc hu]
    exact zero_lt_one

/-- The new factor may be confined to any given open neighborhood of the elliptic point. -/
def KPFiniteOrbitIsolationStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ GLₙ)
    (_hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type) [Fintype I] (_e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (S : Finset (FinitePlace K)) (Φ : ∀ v, SchwartzBruhat (FiniteLocalGL K n v))
    (a : ArchimedeanGL.SmoothCompactKernel K n) (v : FinitePlace K), v ∈ S →
    ∀ (q₀ : RationalGroupPoints K GLₙ),
    let x := Matrix.GeneralLinearGroup.map (algebraMap K (FiniteCompletion K v))
      (GeneralLinearGroupPoints.rationalEquiv K n q₀)
    IsRegularElliptic x → ∀ V : Set (FiniteLocalGL K n v), IsOpen V → x ∈ V →
    ∃ F : ∀ w, SchwartzBruhat (FiniteLocalGL K n w),
      (∀ w, w ≠ v → F w = Φ w) ∧ KPMatrixOrbitalNonvanishing v (F v) x ∧
      (∀ g ∈ tsupport (F v : FiniteLocalGL K n v → ℂ), g ∈ V ∧ IsRegularElliptic g) ∧
      ∀ ρ : Measure (intrinsicSubgroup K T), ∀ q : rationalNormOneSubgroup K GLₙ,
        (∃ y : normOneSubgroup K GLₙ,
          normOnePositiveAverage K GLₙ T i ρ (fullTest K n S F a) (y⁻¹ * q.val * y) ≠ 0) →
        IsTwistedConjugate (rationalNormOneSubgroup K GLₙ) (MonoidHom.id (normOneSubgroup K GLₙ))
          q.val (rationalNormOne K GLₙ q₀)

theorem kpFiniteOrbitIsolation : KPFiniteOrbitIsolationStatement := by
  intro K _ _ n T i hi _ I _ e S Φ a v hv q₀ x hx V hV hVx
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
  obtain ⟨U,hUc,hUo,hUx,hUB,hiso⟩ := ordinaryOrbitIsolation K n v C hCc hEll q₀
    (isRegularSemisimple_of_map _ hx.isRegularSemisimple) B hBo.isOpen hBx
  let F := Function.update Φ v (Hecke.TestFunction.characteristic hUo hUc)
  have hF : F v = Hecke.TestFunction.characteristic hUo hUc := Function.update_self _ _ _
  refine ⟨F,fun w hw => Function.update_of_ne hw _ _,by rw [hF]; exact orbital_characteristic v hx hUo hUc hUx,
    ?_,fun ρ => ?_⟩
  · rw [hF]
    exact fun _ h => hB (hUB (tsupport_characteristic_subset hUo hUc h))
  have hval (y : AdelicGroupPoints K GLₙ) (hy : fullTest K n S F a y ≠ 0) :
      y ∈ tsupport f₀ ∧ finiteComponent K n v (E y) ∈ U := by
    change adelicTestTensor K n a (finiteTest K n S F) (E y) ≠ 0 at hy
    rw [adelicTestTensor_finiteTest] at hy
    obtain ⟨hk,hrest⟩ := mul_ne_zero_iff.mp hy
    obtain ⟨hprod,haway⟩ := mul_ne_zero_iff.mp hrest
    rw [Finset.prod_ne_zero_iff] at hprod
    have hm : F v (finiteComponent K n v (E y)) ≠ 0 := hprod ⟨v,hv⟩ (Finset.mem_univ _)
    rw [hF,characteristic_ne_zero_iff] at hm
    refine ⟨subset_tsupport f₀ ?_,hm⟩
    change adelicTestTensor K n a (finiteTest K n S F₀) (E y) ≠ 0
    rw [adelicTestTensor_finiteTest]
    refine mul_ne_zero hk (mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) haway)
    rintro ⟨w,hw⟩ h
    change F₀ w _ ≠ 0
    by_cases hwv : w = v
    · subst w
      rw [show F₀ v = _ from Function.update_self _ _ _,characteristic_ne_zero_iff]
      exact hUB hm
    · have hh : F w _ ≠ 0 := hprod ⟨w,hw⟩ h
      simpa only [F₀,F,Function.update_of_ne hwv] using hh
  have h := (havg ρ (fullTest K n S F a) (fun y hy => (hval y hy).1)).1
  refine hiso _ (fun z hz => (h z hz).1) ?_
  intro z hz
  obtain ⟨_,y,hy,hyz⟩ := h z hz
  change finiteComponent K n v (E z) ∈ U
  rw [he y z hyz]
  exact (hval y hy).2

#check KPFiniteOrbitIsolationStatement
end Langlands.TraceFormula
