import Langlands.Covering.KazhdanPatterson.KPFixedCentreNormalizedTrace
import Langlands.Covering.KazhdanPatterson.KPTraceNormalizedTensor

/-! # Cutoff traces for restricted tensors with a common normalization -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter _root_.Topology
open scoped Classical RestrictedProduct

/-- A pointwise finite product is uniform on the tuples of each sufficiently large
finite stage when the local functions are eventually one on the level. -/
theorem HasKPTestProduct.of_finprod {ι : Type} {G : ι → Type} [∀ i, Group (G i)]
    {K : ∀ i, Subgroup (G i)} {H : Type} [Group H] {p : (Πʳ i, [G i, K i]) →* H}
    {F : H → ℂ} {f : ∀ i, G i → ℂ} (h : ∀ g, F (p g) = ∏ᶠ i, f i (g i))
    (hu : ∀ᶠ i in cofinite, ∀ g ∈ K i, f i g = 1) : HasKPTestProduct p F f := by
  have ht := eventually_cofinite.mp hu
  filter_upwards [eventually_ge_atTop ht.toFinset] with S hS g hg
  rw [h]
  apply finprod_eq_prod_of_mulSupport_subset
  intro i hi
  by_contra hn
  have hp := of_not_not fun hno => hn (hS (ht.mem_toFinset.mpr hno))
  exact hi (hp _ (hg i hn))

/-- The family of local central averages entering a factored trace. -/
def kpTensorCentralAverages {ι : Type} {G : ι → Type} [∀ i, Group (G i)]
    [∀ i, MeasurableSpace (Subgroup.center (G i))]
    (m : ∀ i, Measure (Subgroup.center (G i))) (ω : ∀ i, Subgroup.center (G i) →* ℂˣ)
    (f : ∀ i, G i → ℂ) : ∀ i, G i → ℂ := fun i => centerAverage (m i) (ω i) (f i)

namespace RestrictedProductCocycleData
open kpTraceCentreCoordinates
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction
variable {ι : Type} [Nonempty ι] {G : ι → Type} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {A : Type} [CommGroup A] (D : RestrictedProductCocycleData K A)

local notation "E" => D.cocycle.Extension
local notation "L" => fun i => NormalizedTwoCocycle.Extension (D.localCocycle i)
local notation "Z" => fun i => Subgroup.center (L i)
variable [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
  (hOpen : ∀ᶠ i in cofinite, IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension))

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

variable [Finite A] [∀ i, TopologicalSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, LocallyCompactSpace (G i)]
  [∀ i, T2Space (D.localCocycle i).Extension]
  [∀ i, SecondCountableTopology (D.localCocycle i).Extension]
  [∀ i, LocallyCompactSpace (D.localCocycle i).Extension]
  [∀ i, MeasurableSpace (Subgroup.center (D.localCocycle i).Extension)]
  [∀ i, BorelSpace (Subgroup.center (D.localCocycle i).Extension)]
  [T2Space D.cocycle.Extension] [SecondCountableTopology D.cocycle.Extension]
  [LocallyCompactSpace D.cocycle.Extension]
  {P M : Type} [CommGroup P] [TopologicalSpace P] [IsTopologicalGroup P]
  [SecondCountableTopology P] [LocallyCompactSpace P] [MeasurableSpace P] [BorelSpace P]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [SecondCountableTopology M]
  (e : D.cocycle.Extension ≃ₜ* P × M)
  (α : Measure P) [α.IsHaarMeasure] [α.IsMulRightInvariant]
  [MeasurableSpace D.cocycle.Extension] [BorelSpace D.cocycle.Extension]
  [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure]
  {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [MeasurableSpace B] [BorelSpace B] (β : B →* D.cocycle.Extension) (δ : Measure B)
  [δ.IsHaarMeasure] {Γ : Subgroup M} (t : KPTraceCentralTest Γ) [t.μ.IsHaarMeasure]
  [DiscreteTopology (Γ.subgroupOf (Subgroup.center M))]

local notation "χₗ" => restriction D.coverMap D.coverMap_mem_center_iff e
local notation "p₀" => MonoidHom.comp (MonoidHom.comp (MonoidHom.snd P M) e.toMonoidHom) D.coverMap

include hOpen α in
set_option maxHeartbeats 2000000 in
/-- The normalization of the product of central averages and the conversion from a
block trace can both be fixed before choosing local tests or a representation. -/
theorem exists_kpTensorTraceScale
    (hπ : ∀ i, IsLocalHomeomorph (projection (D.localCocycle i)))
    (hK : ∀ᶠ i in cofinite, IsCompact (K i : Set (G i)) ∧ IsOpen (K i : Set (G i)))
    (hb : Continuous β) (ho : IsOpenMap β) (hk : (β.ker : Set B).Finite) :
    ∃ (m : ∀ i, Measure (Z i)) (d : ℂ), (∀ i, (m i).IsHaarMeasure) ∧ d ≠ 0 ∧
      ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (R : M →* (V →L[ℂ] V)), (∀ x, Continuous (fun g => R g x)) →
        (∀ z : Subgroup.center M, ∀ x, R z.val x = (t.ω z : ℂ) • x) →
      ∀ (χ : A →* ℂˣ), (∀ a, χ a * t.ω (kpTraceCentreSnd e (D.kpTraceCoefficient a)) = 1) →
      ∀ f : ∀ i, L i → ℂ, D.IsGenuineLocalFactors χ f → (∀ i, Continuous (f i)) →
      (∀ i, HasCompactSupport (f i)) → (∀ᶠ i in cofinite, ∀ g, f i g ≠ 0 → g.right ∈ K i) →
      (∀ g, g ∉ β.range → D.restrictedTensor f g = 0) →
      ∀ a : ℂ, HasKPBlockTrace (fun x => ∫ y, D.restrictedTensor f (β y) • R (e (β y)).2 x ∂δ) a →
        HasKPTraceValue p₀ t R μ (kpTensorCentralAverages m (χₗ t.ω) f) (d * a) := by
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨m,c,hm,hc,h⟩ := D.exists_kpTrace_normalized_cover_tensor hOpen e α t.μ hπ hK
  obtain ⟨d,hd,hs⟩ := exists_kpNormalizedTraceScale e α μ β δ t p₀ hb ho hk c hc
  refine ⟨m,d,hm,hd,?_⟩
  intro V _ _ _ R hR he χ hχ f hf hf' hfK ht hz a ha
  obtain ⟨hcont,hcomp,h1,hp⟩ := h t.ω t.continuous_char χ hχ f hf hf' hfK ht
  unfold kpTensorCentralAverages
  refine hs R hR he _ hcont hcomp hz _ (HasKPTestProduct.of_finprod hp ?_) a ha
  have hu := D.kpTrace_tensor_tail hOpen (t.ω.comp (kpTraceCentreSnd e))
    (t.continuous_char.comp ((e.continuous.comp continuous_subtype_val).snd.subtype_mk _)) hχ hf ht
  filter_upwards [h1,hu] with i hi hi' g hg
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  exact Eventually.of_forall fun z => (hi' g hg z).trans (hi' 1 (D.liftedLevel i).one_mem z).symm

end RestrictedProductCocycleData

namespace kpTraceCentreCoordinates
variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type} [Group H] [TopologicalSpace H]
  (q : (Πʳ i, [G i, K i]) ≃ₜ* H)

local notation "Z" => fun i => Subgroup.center (G i)
variable {P M : Type} [CommGroup P] [TopologicalSpace P]
  [Group M] [TopologicalSpace M] (e : H ≃ₜ* P × M)
  [∀ i, IsTopologicalGroup (G i)]
  [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, MeasurableSpace (Subgroup.center (G i))] [∀ i, BorelSpace (Subgroup.center (G i))]
  [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H] [LocallyCompactSpace H]
  [IsTopologicalGroup P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [IsTopologicalGroup M] [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [MeasurableSpace P] [BorelSpace P]
  (α : Measure P) [α.IsHaarMeasure] [α.IsMulRightInvariant]
  [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure]
  {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [MeasurableSpace B] [BorelSpace B] (β : B →* H) (δ : Measure B)
  [δ.IsHaarMeasure] {Γ : Subgroup M} (t : KPTraceCentralTest Γ) [t.μ.IsHaarMeasure]
  [DiscreteTopology (Γ.subgroupOf (Subgroup.center M))]

local notation "χₗ" => restriction q.toMonoidHom (linear_centre q) e
local notation "p₀" => MonoidHom.comp (MonoidHom.comp (MonoidHom.snd P M) e.toMonoidHom) q.toMonoidHom

include α in
set_option maxHeartbeats 1500000 in
/-- The same uniform trace realization for the ordinary restricted product. -/
theorem exists_kpLinearTensorTraceScale
    (hK : ∀ᶠ i in cofinite, IsCompact (K i : Set (G i)) ∧ IsOpen (K i : Set (G i)))
    (hb : Continuous β) (ho : IsOpenMap β) (hk : (β.ker : Set B).Finite) :
    ∃ (m : ∀ i, Measure (Z i)) (d : ℂ), (∀ i, (m i).IsHaarMeasure) ∧ d ≠ 0 ∧
      ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (R : M →* (V →L[ℂ] V)), (∀ x, Continuous (fun g => R g x)) →
        (∀ z : Subgroup.center M, ∀ x, R z.val x = (t.ω z : ℂ) • x) →
      ∀ f : ∀ i, G i → ℂ, (∀ i, Continuous (f i)) → (∀ i, HasCompactSupport (f i)) →
      (∀ᶠ i in cofinite, ∀ g, f i g = if g ∈ K i then 1 else 0) →
      (∀ g, g ∉ β.range → linearTensor q f g = 0) →
      ∀ a : ℂ, HasKPBlockTrace (fun x => ∫ y, linearTensor q f (β y) • R (e (β y)).2 x ∂δ) a →
        HasKPTraceValue p₀ t R μ (kpTensorCentralAverages m (χₗ t.ω) f) (d * a) := by
  obtain ⟨m,c,hm,hc,h⟩ := exists_kpTrace_normalized_linear_tensor q e α t.μ hK
  obtain ⟨d,hd,hs⟩ := exists_kpNormalizedTraceScale e α μ β δ t p₀ hb ho hk c hc
  refine ⟨m,d,hm,hd,?_⟩
  intro V _ _ _ R hR he f hf hfK ht hz a ha
  obtain ⟨hcont,hcomp,h1,hp⟩ := h t.ω t.continuous_char f hf hfK ht
  unfold kpTensorCentralAverages
  refine hs R hR he _ hcont hcomp hz _ (HasKPTestProduct.of_finprod hp ?_) a ha
  filter_upwards [h1,ht] with i hi hi' g hg
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  simp only [hi', mul_one, (K i).mul_mem_cancel_right hg]

end kpTraceCentreCoordinates
end Langlands.KazhdanPatterson
