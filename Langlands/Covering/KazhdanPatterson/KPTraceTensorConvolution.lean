import Langlands.Covering.KazhdanPatterson.KPTraceLevelConvolution
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicTensor
import Langlands.Covering.KazhdanPatterson.KPTraceSupercuspFactor

/-! # From local convolution factors to a covering test -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.Topology Filter Global KTheory NumberField Hecke
open NormalizedTwoCocycle.Extension (projection projection_surjective range_inl_eq_ker_projection)
open scoped Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction

/-- The local convolutions give the prescribed factors up to a nonzero scalar. -/
def kpTraceLocalConvolution {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, MeasurableSpace (G i)] (m : ∀ i, Measure (G i)) (f g u : ∀ i, G i → ℂ) : Prop :=
  ∀ i, ∃ c : ℂ, c ≠ 0 ∧ ∀ x, convolutionIntegral (m i) (f i) (g i) x = c * u i x

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "L" => fun v => GeneralLinear r (KTheory.placeCompletion K v)
local notation "J" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r
variable {A : Type} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
local notation "E" => D.cocycle.Extension
local notation "B" => fun v => NormalizedTwoCocycle.Extension (D.localCocycle v)
private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
variable {ε : A →* ℂˣ}
  {f g h : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear r (KTheory.placeCompletion K w) → ℂ}
  {u b t : ∀ w : KTheory.NumberFieldPlace K, (D.localCocycle w).Extension → ℂ}

omit [Finite A] [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] [NeZero n] in
theorem kpTraceTensorFactors.hasCoverFactor (hu : kpTraceTensorFactors D ε f u) (v : Global.FinitePlace K) :
    HasCoverFactor D v (D.restrictedTensor u) (u (.inl v)) := by
  have h := hu.2.2.2.1
  exact hasCoverFactor_of_finprod D v u h.restrictedTensor_coverMap h.hasFiniteMulSupport

include hOpen hπ in
theorem kpTraceTensorFactors.restrictedCover (hu : kpTraceTensorFactors D ε f u) :
    kpTraceRestrictedFactors D.coverMap u (D.restrictedTensor u) := by
  let := D.adelic_isTopologicalGroup hOpen
  let := (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).t2Space
  let : ∀ i : V, T2Space ((L) i) := fun i => (kpTrace_place_topology K r i).1
  obtain ⟨_,_,_,hg,hc,hk,hs⟩ := hu
  have hprod : kpTraceProjectedProduct D.coverMap (fun i => (J i : Set ((L) i)))
      (fun i => projection (D.localCocycle i)) u (D.restrictedTensor u) :=
    ⟨hc,hk,hg.eventually_eq_one,hs,hg.restrictedTensor_coverMap⟩
  have hp := D.adelicProjection_isLocalHomeomorph hOpen hπ
  have hproper : IsProperMap (projection D.cocycle) := by
    apply Global.isProperMap_groupHom_of_finiteKernel hp.continuous hp.isOpenMap (projection_surjective _)
    rw [← range_inl_eq_ker_projection]
    exact Set.finite_range _
  have he (x : D.RestrictedLocalCovers) (i : V) :
      projection D.cocycle (D.coverMap x) i = projection (D.localCocycle i) (x i) := rfl
  obtain ⟨h₁,h₂⟩ := hprod.global (D.coverMap_isOpenQuotientMap hOpen).isQuotientMap hproper
    (fun i => (hπ i).continuous) he ((kpTrace_compact_open_levels (K := K) n r).mono fun _ hi => hi.1)
  exact ⟨h₁,h₂,hc,hk,hg.eventually_eq_one,hg.restrictedTensor_coverMap⟩

include hOpen hπ in
theorem kpTraceTensorFactors.coverConvolution [MeasurableSpace E] [BorelSpace E]
    [∀ i, MeasurableSpace (D.localCocycle i).Extension] [∀ i, BorelSpace (D.localCocycle i).Extension]
    (μ : Measure E) [μ.IsHaarMeasure] [SigmaFinite μ] [μ.IsMulRightInvariant]
    (m : ∀ i : V, Measure (B i)) [∀ i, (m i).IsHaarMeasure] [∀ i, SigmaFinite (m i)]
    [∀ i, (m i).IsInvInvariant]
    (hu : kpTraceTensorFactors D ε f u) (hb : kpTraceTensorFactors D ε g b)
    (ht : kpTraceTensorFactors D ε h t) (hc : kpTraceLocalConvolution m u b t) :
    ∃ a : ℂ, D.restrictedTensor t = a • convolutionIntegral μ (D.restrictedTensor u) (D.restrictedTensor b) := by
  let := D.adelic_isTopologicalGroup hOpen
  have hp (i : V) := kpTrace_place_topology K r i
  let : ∀ i : V, T2Space ((L) i) := fun i => (hp i).1
  let : ∀ i : V, LocallyCompactSpace ((L) i) := fun i => (hp i).2.1
  let : ∀ i : V, SecondCountableTopology ((L) i) := fun i => (hp i).2.2
  have hl (i : V) := kpTrace_local_cover_topology (D.localCocycle i) (hπ i)
  let : ∀ i : V, T2Space (B i) := fun i => (hl i).1
  let : ∀ i : V, SecondCountableTopology (B i) := fun i => (hl i).2.2
  exact (hu.restrictedCover D hOpen hπ).convolution μ m
    (D.coverMap_isOpenQuotientMap hOpen).continuous D.coverMap_surjective
    (hb.restrictedCover D hOpen hπ) (ht.restrictedCover D hOpen hπ) (hu.squareTail D hb).2 hc

open kpTraceCentreCoordinates
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n r
local notation "G" => AdelicGL K r

omit [Finite A] [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
theorem kpTraceTensorFactors.restrictedLinear (hu : kpTraceTensorFactors D ε f u) :
    kpTraceRestrictedFactors (MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv Q)) f
      (linearTensor Q f) := by
  let := (kpTrace_adelic_topology K r).1
  let : ∀ i : V, T2Space ((L) i) := fun i => (kpTrace_place_topology K r i).1
  let q := Q
  have hq : IsQuotientMap q.toMonoidHom := q.toHomeomorph.isQuotientMap
  have hp : IsProperMap q.symm := q.symm.toHomeomorph.isProperMap
  have he (x : Πʳ i, [(L) i, J i]) (i : V) : q.symm (q.toMonoidHom x) i = id (x i) := by
    change q.symm (q x) i = x i
    rw [q.symm_apply_apply]
  obtain ⟨hf,hfK,ht,_⟩ := hu
  have hprod : kpTraceProjectedProduct q.toMonoidHom (fun i => (J i : Set ((L) i)))
      (fun i => (id : (L) i → (L) i)) f (linearTensor q f) := by
    refine ⟨hf,hfK,?_,?_,linearTensor_apply q f⟩
    · exact ht.mono fun i hi g hg => (hi g).trans (ite_eq_left hg)
    · exact ht.mono fun i hi g hg => by
        by_contra hn
        exact hg ((hi g).trans (ite_eq_right hn))
  obtain ⟨h₁,h₂⟩ := hprod.global hq hp (fun _ => continuous_id) he
    ((kpTrace_compact_open_levels (K := K) n r).mono fun _ hi => hi.1)
  exact ⟨h₁,h₂,hf,hfK,hprod.level,hprod.product⟩

omit [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
theorem kpTraceTensorFactors.linearConvolution [MeasurableSpace G] [BorelSpace G]
    [∀ i : V, MeasurableSpace ((L) i)] [∀ i : V, BorelSpace ((L) i)]
    (μ : Measure G) [μ.IsHaarMeasure] [SigmaFinite μ] [μ.IsMulRightInvariant]
    (m : ∀ i : V, Measure ((L) i)) [∀ i, (m i).IsHaarMeasure] [∀ i, SigmaFinite (m i)]
    [∀ i, (m i).IsInvInvariant]
    (hu : kpTraceTensorFactors D ε f u) (hb : kpTraceTensorFactors D ε g b)
    (ht : kpTraceTensorFactors D ε h t) (hc : kpTraceLocalConvolution m f g h) :
    ∃ a : ℂ, linearTensor Q h = a • convolutionIntegral μ (linearTensor Q f) (linearTensor Q g) := by
  let : ∀ i : V, T2Space ((L) i) := fun i => (kpTrace_place_topology K r i).1
  let : ∀ i : V, SecondCountableTopology ((L) i) := fun i => (kpTrace_place_topology K r i).2.2
  exact (hu.restrictedLinear D).convolution μ m (Q).continuous (Q).surjective
    (hb.restrictedLinear D) (ht.restrictedLinear D) (hu.squareTail D hb).1 hc

end Langlands.KazhdanPatterson
