import Langlands.Covering.KazhdanPatterson.KPTraceAdaptedUnit
import Langlands.Covering.KazhdanPatterson.KPTraceTensorTraceClass

/-! # Reduction of adelic test factorization to the infinite places -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u
open Filter MeasureTheory Topology Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Hecke IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open scoped Classical
namespace Langlands.KazhdanPatterson
open NormalizedTwoCocycle.Extension (projection inl inl_injective)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "Y" => fun w => NormalizedTwoCocycle.Extension (D.localCocycle w)
variable [∀ i, MeasurableSpace (D.localCocycle i).Extension]
variable {ε : A →* ℂˣ}
  {f : ∀ i : KTheory.NumberFieldPlace K, GeneralLinear r (KTheory.placeCompletion K i) → ℂ}
  {t : ∀ i : KTheory.NumberFieldPlace K, (D.localCocycle i).Extension → ℂ}

/-- Local smoothness, with the slice convention of `kpTraceSmoothFactors`. -/
def kpTraceSmoothAt : ∀ i : V, (Y i → ℂ) → Prop
  | .inl _, b => IsLocallyConstant b
  | .inr w, b => ∀ g, ∃ h ∈ ArchimedeanGL.smoothFunctions K r,
      ∀ᶠ y in 𝓝 (1 : Y (.inr w)), ∀ x : InfiniteAdelicGL K r,
        projection (D.localCocycle (.inr w)) y =
          Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w) x → b (g*y) = h x

/-- The local inputs are smooth, compactly supported and anti-genuine. -/
def kpTraceInputAt (ε : A →* ℂˣ) (i : V) (b : Y i → ℂ) : Prop :=
  kpTraceSmoothAt D i b ∧ Continuous b ∧ HasCompactSupport b ∧
    ∀ a g, b (inl (D.localCocycle i) a * g) = (ε⁻¹ a : ℂ) * b g

/-- Convolution factorization up to a nonzero multiple at every infinite place. -/
def kpTraceArchConvolution (m : ∀ i : V, Measure (Y i)) (ε : A →* ℂˣ) (t : ∀ i : V, Y i → ℂ) : Prop :=
  ∀ w : NumberField.InfinitePlace K, ∃ p q : Y (.inr w) → ℂ,
    kpTraceInputAt D ε (.inr w) p ∧ kpTraceInputAt D ε (.inr w) q ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, convolutionIntegral (m (.inr w)) p q y = c * t (.inr w) y

include hOpen hπ in
omit [∀ i, MeasurableSpace (D.localCocycle i).Extension] in
private theorem inputTensor (ht : kpTraceTensorFactors D ε f t)
    (p : ∀ i : V, Y i → ℂ) (hp : ∀ i, kpTraceInputAt D ε i (p i))
    (he : ∀ᶠ i in cofinite, p i = t i) :
    letI := D.adelicTopology
    kpTraceTensorFactors D ε f p ∧ Covering.CentralCover.IsCoverTestFunction (kpCoverProjection D)
      (D.restrictedTensor p) := by
  let := D.adelicTopology
  obtain ⟨h₁,h₂,h₃,hg,_,_,hs⟩ := ht
  have h : kpTraceTensorFactors D ε f p := by
    refine ⟨h₁,h₂,h₃,⟨fun i => (hp i).2.2.2,?_⟩,fun i => (hp i).2.1,fun i => (hp i).2.2.1,?_⟩
    · filter_upwards [he,hg.eventually_eq_one] with i hi hi'
      rwa [hi]
    · filter_upwards [he,hs] with i hi hi'
      rwa [hi]
  exact ⟨h,h.coverTest D hOpen hπ ⟨fun v => (hp (.inl v)).1,fun w => (hp (.inr w)).1⟩⟩

include hπ in
omit [NeZero n] [∀ i, MeasurableSpace (D.localCocycle i).Extension] in
theorem kpTrace_finite_cover_topology (v : Global.FinitePlace K) :
    T2Space (Y (.inl v)) ∧ LocallyCompactSpace (Y (.inl v)) ∧ TotallyDisconnectedSpace (Y (.inl v)) := by
  obtain ⟨ht,hl,hs⟩ := kpTrace_place_topology K r (.inl v)
  obtain ⟨ht',hl',_⟩ := kpTrace_local_cover_topology (D.localCocycle (.inl v)) (hπ _)
  have : TotallyDisconnectedSpace ((L) (.inl v)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (HeightOneSpectrum.adicAbv K v).Completion r
  refine ⟨ht',hl',totallyDisconnectedSpace_iff_connectedComponent_subsingleton.mpr fun x => ?_⟩
  have hc := (isPreconnected_connectedComponent (x := x)).image _ (hπ (.inl v)).continuous.continuousOn
  apply isPreconnected_connectedComponent.isDiscrete_iff_subsingleton.mp
  apply Set.Finite.isDiscrete
  apply (Set.finite_range (fun a : A => (⟨a,x.right⟩ : Y (.inl v)))).subset
  intro y hy
  have he : y.right = x.right := hc.subsingleton (Set.mem_image_of_mem _ hy)
    (Set.mem_image_of_mem _ mem_connectedComponent)
  exact ⟨y.left,by rw [← he]⟩

variable [∀ i, BorelSpace (D.localCocycle i).Extension]
variable {v : Global.FinitePlace K} {B : Type u} [CommGroup B]
  {τ : CentralTwoCocycle (GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) B}
  [TopologicalSpace τ.Extension] [MeasurableSpace τ.Extension]
  (e : (D.localCocycle (.inl v)).Extension ≃* τ.Extension)

include hOpen hπ in
theorem kpTraceTensorFactors.supercuspTensor (m : ∀ i : V, Measure (Y i)) [∀ i, (m i).IsHaarMeasure]
    (ht : kpTraceTensorFactors D ε f t)
    (hl : ∀ v : Global.FinitePlace K, IsLocallyConstant (t (.inl v)))
    (ha : kpTraceArchConvolution D m ε t)
    {b : τ.Extension → ℂ} (he : t (.inl v) = b ∘ e) (hb : IsCoverSupercuspForm τ b) :
    kpTraceSupercuspTensor D e m ε t := by
  let P (i : V) := kpTraceLevelUnit (D.liftedLevel i) (inl (D.localCocycle i)) ε⁻¹ (t i)
  have hex (i : V) : ∃ p q : Y i → ℂ, kpTraceInputAt D ε i p ∧ kpTraceInputAt D ε i q ∧
      (∃ c : ℂ, c ≠ 0 ∧ ∀ y, convolutionIntegral (m i) p q y = c * t i y) ∧
      (i ∉ Set.range Sum.inr → q = t i ∧ (P i → p = t i)) := by
    rcases i with v'|w
    · have h : kpTraceInputAt D ε (.inl v') (t (.inl v')) :=
        ⟨hl v',ht.2.2.2.2.1 _,ht.2.2.2.2.2.1 _,ht.2.2.2.1.genuine _⟩
      by_cases hp : P (.inl v')
      · exact ⟨_,_,h,h,hp.convolution _ h.2.1 h.2.2.1 h.2.2.2
          (hp.left (D.localCocycle _).inl_mem_center),fun _ => ⟨rfl,fun _ => rfl⟩⟩
      obtain ⟨ht',hl',hd'⟩ := kpTrace_finite_cover_topology D hπ v'
      obtain ⟨p,hp'⟩ := exists_kpTraceAdaptedUnit (inl_injective (D.localCocycle (.inl v')))
        ε⁻¹ (hl v') h.2.2.1
      obtain ⟨hs,hk,hg,hc⟩ := hp'.properties (m (.inl v')) h.2.2.2
      exact ⟨p,_,⟨hs,hs.continuous,hk,hg⟩,h,hc,fun _ => ⟨rfl,fun h' => (hp h').elim⟩⟩
    · obtain ⟨p,q,hp,hq,hc⟩ := ha w
      exact ⟨p,q,hp,hq,hc,fun h => (h ⟨w,rfl⟩).elim⟩
  choose p q hp hq hc hfix using hex
  have hi : ∀ᶠ i : V in cofinite, i ∉ Set.range Sum.inr := (Set.finite_range _).compl_mem_cofinite
  obtain ⟨hpf,hpt⟩ := inputTensor D hOpen hπ ht p hp
    ((hi.and (ht.levelUnit D)).mono fun i h => (hfix i h.1).2 h.2)
  obtain ⟨hqf,hqt⟩ := inputTensor D hOpen hπ ht q hq (hi.mono fun i h => (hfix i h).1)
  exact ⟨f,f,f,p,q,b,hpf,hqf,ht,hc,hpt,hqt,((hfix (.inl v) (by simp)).1).trans he,hb⟩

end Langlands.KazhdanPatterson
