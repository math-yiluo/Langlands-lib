import Langlands.Covering.KazhdanPatterson.KPComplexSplittingFactors
import Langlands.Covering.KazhdanPatterson.KPPlaceSplitIntertwiners
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerTensorLaws

/-! # A simultaneous complex lift near the identity in rank two -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology Langlands.Global Langlands.Covering.GenuineAutomorphic
open NumberField (IsTotallyComplex)
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "Place" => NumberField.InfinitePlace K
local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "E[" w "]" => kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex w) 2
local notation "ec[" w "]" => NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
  (IsTotallyComplex.isComplex w)

/-- The component of an archimedean matrix in complex coordinates. -/
def kpRankTwoComplexEval (w : Place) : InfiniteAdelicGL K 2 →* G :=
  Matrix.GeneralLinearGroup.map (ec[w].toRingHom.comp
    (Pi.evalRingHom (fun v : Place => v.Completion) w))

omit [NumberField K] in
theorem continuous_kpRankTwoComplexEval (w : Place) : Continuous (kpRankTwoComplexEval w) := by
  have he : Continuous ec[w] :=
    (ArchimedeanPlaceModel.ofIsComplex (IsTotallyComplex.isComplex w)).isometry_ringEquiv.continuous
  exact Continuous.generalLinearGroup_map (he.comp (continuous_apply w))

variable {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)

local notation "p" => kpNumberFieldAdelicProjection D

include hj in
omit [NeZero n] [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
theorem continuous_kpRankTwoComplexLiftFamily :
    Continuous (kpComplexLiftFamily D j) := by
  let S : Set V := (Set.range Sum.inr)ᶜ
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr (Set.finite_range _).compl_mem_cofinite
  let f (x : Place → G) : Πʳ v, [(D.localCocycle v).Extension, D.liftedLevel v]_[𝓟 S] :=
    ⟨kpComplexLiftComponent D j x, eventually_principal.mpr (by
      rintro (v | w) hv
      · exact (D.liftedLevel (.inl v)).one_mem
      · exact (hv ⟨w, rfl⟩).elim)⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr <|
    continuous_pi fun v => by
      cases v with
      | inl v => exact continuous_const (y := (1 : (D.localCocycle (.inl v)).Extension))
      | inr w => exact (hj w).1.comp (continuous_apply w)
  exact (RestrictedProduct.continuous_inclusion hS).comp hf

include hj in
omit [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
theorem kpRankTwoComplexLiftFamily_projection (x : InfiniteAdelicGL K 2) :
    p (D.coverMap (kpComplexLiftFamily D j (fun w => kpRankTwoComplexEval w x))) =
      AdelicGL.ofInfinite K 2 x := by
  apply kpAdelicGL_ext
  rintro (v | w)
  · rw [kpAdelicGLEval_projection_coverMap, kpComplexLiftFamily_inl, kpAdelicGLEval_inl_ofInfinite]
    rfl
  · rw [kpAdelicGLEval_projection_coverMap, kpComplexLiftFamily_inr]
    apply E[w].injective
    exact ((hj w).2 _).trans (Units.ext (Matrix.ext fun _ _ => rfl))

include hj in
/-- Near one the adelic lift of a purely archimedean matrix is forced to be
its simultaneous split lift, for any family of continuous complex splittings. -/
theorem eventually_eq_coverMap_kpRankTwoComplexLiftFamily
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) :
    letI := D.adelicTopology
    ∀ᶠ y in 𝓝 (1 : D.cocycle.Extension), ∀ x : InfiniteAdelicGL K 2,
      p y = AdelicGL.ofInfinite K 2 x →
      y = D.coverMap (kpComplexLiftFamily D j (fun w => kpRankTwoComplexEval w x)) := by
  let := D.adelicTopology
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  let lift (x : InfiniteAdelicGL K 2) :=
    D.coverMap (kpComplexLiftFamily D j (fun w => kpRankTwoComplexEval w x))
  have hl : Continuous lift := (D.coverMap_isOpenQuotientMap hOpen).continuous.comp
    ((continuous_kpRankTwoComplexLiftFamily D hj).comp (continuous_pi continuous_kpRankTwoComplexEval))
  have hl1 : lift 1 = 1 := by
    have he : (fun w : Place => kpRankTwoComplexEval w 1) = 1 := funext fun w => map_one _
    dsimp only [lift]
    rw [he, map_one, map_one]
  let t (y : D.cocycle.Extension) := lift (AdelicGL.infinite K 2 (p y))
  have ht : Continuous t := hl.comp ((AdelicGL.infinite K 2).continuous.comp hp.continuous)
  have ht1 : t 1 = 1 := by simp only [t, map_one, hl1]
  obtain ⟨U, hu, h1, hinj⟩ := hp.isLocallyInjective (1 : D.cocycle.Extension)
  filter_upwards [hu.mem_nhds h1, (ht.tendsto' 1 1 ht1).eventually (hu.mem_nhds h1)] with y hy hty
  intro x hx
  have he : t y = lift x := by
    dsimp only [t]
    rw [hx, show AdelicGL.infinite K 2 (AdelicGL.ofInfinite K 2 x) = x from Units.ext rfl]
  exact hinj hy (he ▸ hty : lift x ∈ U) (hx.trans (kpRankTwoComplexLiftFamily_projection D hj x).symm)

end Langlands.KazhdanPatterson
