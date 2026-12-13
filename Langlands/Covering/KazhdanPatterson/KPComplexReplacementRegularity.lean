import Langlands.Covering.KazhdanPatterson.KPComplexSphericalInterpolation
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceSmooth
import Langlands.Covering.KazhdanPatterson.KPPlaceHeightFactorization

/-! # Regularity of a section after replacement of the complex factors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open Langlands.Archimedean IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" => NumberField.InfinitePlace K
local notation "G" => GeneralLinear r ℂ
local notation "Families" => V → (Fin r → ℂ) → G → ℂ


variable [IsTotallyComplex K]
variable {D} {j : KPComplexPlaceLiftFamily D}
local notation "q" => kpSplitComplexCoordinates D
local notation "J" => kpAdelicComplexLift D j
set_option hygiene false in
local notation "Sec" => ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
  (projection (D.localCocycle (.inr v)) (j v g)) = g
local notation "B" => kpSplitFinitePart j
open Filter _root_.Topology Langlands.Global.PrimitiveAdelicHeight
open scoped ContDiff Manifold Matrix.Norms.Operator

local notation "repl" => kpReplaceComplexFactors j
local notation "P" => (fun (v : V) => ArchimedeanPlaceModel.ofIsComplex (IsTotallyComplex.isComplex v))

theorem kpReplaceComplexFactors_right (hj : Sec) {f : E → ℂ} (y : V → G) (F : V → G → ℂ)
    {t : E} (ht : t ∈ kpFiniteAdelicCover D) (hf : ∀ x, f (x * t) = f x) (g : E) :
    repl f y F (g * t) = repl f y F g := by
  rw [kpReplaceComplexFactors, kpReplaceComplexFactors, kpSplitFinitePart_mul hj,
    kpSplitFinitePart_of_finite ht, map_mul, (kpSplitComplexCoordinates_eq_one_iff _).mpr ht,
    mul_one, mul_assoc, ← (kpAdelicComplexLift_commute hj y ht).eq, ← mul_assoc, hf]

theorem kpReplaceComplexFactors_spherical (hj : Sec) {f : E → ℂ} (y : V → G) (F : V → G → ℂ)
    {X : Set (KTheory.NumberFieldPlace K)}
    (hf : ∀ t ∈ D.liftedLevelAway X, ∀ x, f (x * t) = f x) :
    ∀ t ∈ D.liftedLevelAway X, ∀ x, repl f y F (x * t) = repl f y F x := by
  intro t ht
  refine kpReplaceComplexFactors_right hj y F ?_ (hf t ht)
  obtain ⟨z, hz, -, he⟩ := D.mem_liftedLevelAway_iff.mp ht
  rw [← he]
  exact D.infinite_kpNumberFieldAdelicProjection_coverMap hz

private theorem continuous_component (v : V) : Continuous ((P v).component (n := r)) := by
  let M := P v
  have he : Continuous (ArchimedeanPlaceModel.evaluate M.place) := continuous_apply _
  exact (Continuous.generalLinearGroup_map (f := M.ringEquiv.toRingHom)
    M.isometry_ringEquiv.continuous).comp
    ((Continuous.generalLinearGroup_map he).comp (AdelicGL.infinite K r).continuous)

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_component (v : V) (a : G) {F : G → ℂ}
    (hF : ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ F) :
    (fun x : InfiniteAdelicGL K r => F (a * (P v).component (AdelicGL.ofInfinite K r x))) ∈
      ArchimedeanGL.smoothFunctions K r := by
  let : CompleteSpace (ArchimedeanMatrix K r) :=
    inferInstanceAs (CompleteSpace (Fin r → Fin r → NumberField.mixedEmbedding.mixedSpace K))
  have : LocallyCompactSpace (ArchimedeanMatrix K r) :=
    inferInstanceAs (LocallyCompactSpace
      (Fin r → Fin r → NumberField.mixedEmbedding.mixedSpace K))
  let ρ : ArchimedeanGL K r →* G := (P v).component.comp
    ((AdelicGL.ofInfinite K r).toMonoidHom.comp
      (archimedeanGLCoordinates K r).symm.toMulEquiv.toMonoidHom)
  have hρ : Continuous ρ := (continuous_component v).comp ((AdelicGL.ofInfinite K r).continuous.comp
    (archimedeanGLCoordinates K r).symm.continuous)
  let : MeasurableSpace (ArchimedeanGL K r) := borel _
  have : BorelSpace (ArchimedeanGL K r) := ⟨rfl⟩
  have : LocallyCompactSpace (ArchimedeanGL K r) :=
    (Units.isOpenEmbedding_val (R := ArchimedeanMatrix K r)).locallyCompactSpace
  have hs := LinearLieGroup.finiteDimensionalUnitHomSmooth (ArchimedeanMatrix K r)
    (ArchimedeanGL K r) (Matrix (Fin r) (Fin r) ℂ) MeasureTheory.Measure.haar ρ hρ
  exact hF.comp (contMDiff_const.mul hs)

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

omit [NeZero n] in
include hOpen in
theorem continuous_kpAdelicComplexLift (hj : IsKPComplexPlaceSplitting D j) :
    letI := D.adelicTopology
    Continuous J := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let cut (S : Finset V) (x : V → G) (v : V) := if v ∈ S then x v else 1
  have hc (S : Finset V) : Continuous (fun x => J (cut S x)) := by
    induction S using Finset.induction_on with
    | empty =>
      have he (x : V → G) : cut ∅ x = 1 := funext fun _ => by simp [cut]
      simp only [he]
      exact continuous_const
    | @insert v S hv ih =>
      have he (x : V → G) : cut (insert v S) x = Pi.mulSingle v (x v) * cut S x := by
        funext w
        by_cases hw : w = v
        · subst w; simp [cut, hv]
        · simp [cut, hw]
      simp only [he, map_mul, kpAdelicComplexLift_single]
      exact ((D.continuous_localEmbedding hOpen (.inr v)).comp
        ((hj v).1.comp (continuous_apply v))).mul ih
  have he (x : V → G) : cut Finset.univ x = x := funext fun _ => by simp [cut]
  simpa only [he] using hc Finset.univ

/-- Regularity requirements for replacing the complex factors of a continuous
finite-level function on the cover. -/
def KPComplexReplacementRegularity (j : KPComplexPlaceLiftFamily D) (f : E → ℂ)
    (y : V → G) (F : V → G → ℂ) : Prop :=
  letI := D.adelicTopology
  let φ := kpReplaceComplexFactors j f y F
  Continuous φ ∧ IsArchimedeanSmooth p φ ∧ HasFiniteLevel p φ


include hOpen hπ in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem kpComplexReplacementRegularity (hj : IsKPComplexPlaceSplitting D j) {f : E → ℂ}
    (hc : letI := D.adelicTopology; Continuous f)
    (hl : letI := D.adelicTopology; HasFiniteLevel p f) (y : V → G) {F : V → G → ℂ}
    (hF : ∀ v, ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ (F v)) :
    KPComplexReplacementRegularity j f y F := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have hsec : Sec := fun v => (hj v).2
  have hq : Continuous q := continuous_pi fun v =>
    (continuous_component v).comp (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
  have hb : Continuous B := continuous_id.mul ((continuous_kpAdelicComplexLift hOpen hj).comp hq).inv
  refine ⟨(hc.comp (hb.mul continuous_const)).mul ?_, ?_, ?_⟩
  · exact continuous_finsetProd _ fun v _ => (hF v).continuous.comp ((continuous_apply v).comp hq)
  · intro g
    let b := f (B g * J y)
    let A₁ (v : V) (x : InfiniteAdelicGL K r) :=
      F v (q g v * (P v).component (AdelicGL.ofInfinite K r x))
    have hprod := prod_mem_archimedeanSmoothFunctions Finset.univ A₁
      (fun v _ => smooth_component v (q g v) (hF v))
    refine ⟨⟨_, (ArchimedeanGL.smoothFunctions K r).smul_mem b hprod⟩, ?_⟩
    have ht : Tendsto B (𝓝 1) (𝓝 1) := by
      simpa only [kpSplitFinitePart, map_one, inv_one, mul_one] using hb.tendsto 1
    filter_upwards [ht.eventually hl] with t ht'
    intro x hx
    change repl f y F (g * t) = b * ∏ v, A₁ v x
    rw [kpReplaceComplexFactors, kpSplitFinitePart_mul hsec, mul_assoc,
      ← (kpAdelicComplexLift_commute hsec y (kpSplitFinitePart_mem hsec t)).eq,
      ← mul_assoc, ht' (kpSplitFinitePart_mem hsec t), map_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    change F v (q g v * (P v).component (p t)) = _
    rw [hx]
  · filter_upwards [hl] with t ht
    intro h
    exact kpReplaceComplexFactors_right hsec y F h (ht h)

private theorem finite_products {X ι : Type*} [Fintype ι] (b : X → ℂ)
    (W : ι → Submodule ℂ (X → ℂ)) (h : ∀ i, FiniteDimensional ℂ (W i)) :
    ∃ U : Submodule ℂ (X → ℂ), FiniteDimensional ℂ U ∧
      ∀ (c : ℂ) (φ : ι → X → ℂ), (∀ i, φ i ∈ W i) →
        (fun x => c * b x * ∏ i, φ i x) ∈ U := by
  suffices ∀ s : Finset ι, ∃ U : Submodule ℂ (X → ℂ), U.FG ∧
      ∀ (c : ℂ) (φ : ι → X → ℂ), (∀ i, φ i ∈ W i) →
        (fun x => c * b x * ∏ i ∈ s, φ i x) ∈ U by
    obtain ⟨U, hU, hmem⟩ := this .univ
    exact ⟨U, Module.Finite.iff_fg.mpr hU, hmem⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Submodule.span ℂ {b}, Submodule.fg_span_singleton _, fun c φ _ => ?_⟩
    simp only [Finset.prod_empty, mul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton b))
  | @insert i s hi ih =>
    obtain ⟨U, hU, hmem⟩ := ih
    refine ⟨W i * U, (Module.Finite.iff_fg.mp (h i)).mul hU, fun c φ hφ => ?_⟩
    convert Submodule.mul_mem_mul (hφ i) (hmem c φ hφ) using 1
    funext x
    rw [Finset.prod_insert hi, Pi.mul_apply, mul_left_comm]

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
set_option maxHeartbeats 600000 in
theorem kpReplaceComplexFactors_compactFinite (hj : Sec) {f : E → ℂ} {ε : A →* ℂˣ}
    (hf : IsGenuine (inl D.cocycle) ε f) (y : V → G) {F : V → G → ℂ}
    (hF : ∀ v, F v ∈ kFiniteVectors (Whittaker.rightTranslation ℂ G) (unitaryCompact ℂ r)) :
    IsInfiniteCompactFinite p (repl f y F) := by
  let W (v : V) := Submodule.span ℂ (Set.range fun t : unitaryCompact ℂ r =>
    Whittaker.rightTranslation ℂ G t.val (F v))
  let L (v : V) : (G → ℂ) →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun φ g => φ (q g v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hW (v : V) : FiniteDimensional ℂ ((W v).map (L v)) := by
    let : FiniteDimensional ℂ (W v) := hF v
    infer_instance
  obtain ⟨U, hU, hmem⟩ := finite_products (fun g => f (B g * J y)) _ hW
  apply Submodule.finiteDimensional_of_le (S₂ := U) (Submodule.span_le.mpr ?_)
  rintro _ ⟨t, rfl⟩
  obtain ⟨x, hx, he⟩ := t.property
  change AdelicGL.ofInfinite K r x = p t.val at he
  have ht (v : V) : q t.val v ∈ unitaryCompact ℂ r := by
    rw [kpSplitComplexCoordinates_apply, ← he, kpAdelicGLEval_ofInfinite_inr]
    exact ((mem_standardInfiniteCompact_iff K r x).mp hx).2 ⟨v, IsTotallyComplex.isComplex v⟩
  have ht' : B t.val = inl D.cocycle (B t.val).left := by
    apply kpSplitFinitePart_of_archimedean hj
    intro v
    rw [placeCoordinate_eq_kpAdelicGLEval, ← he, kpAdelicGLEval_ofInfinite_inl]
  change (fun g => repl f y F (g * t.val)) ∈ U
  convert hmem (ε (B t.val).left) (fun v => L v (fun z => F v (z * q t.val v)))
    (fun v => ⟨_, Submodule.subset_span ⟨⟨_, ht v⟩, rfl⟩, rfl⟩) using 1
  funext g
  rw [kpReplaceComplexFactors, kpSplitFinitePart_mul hj, map_mul, ht',
    ← kpNumberFieldAdelicProjection_ker_commute D _ (kpNumberFieldAdelicProjection_inl D _) _,
    mul_assoc, hf]
  rfl

end Langlands.KazhdanPatterson
