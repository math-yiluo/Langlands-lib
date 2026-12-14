import Langlands.Covering.KazhdanPatterson.KPTraceCentreCharacter
import Langlands.Covering.KazhdanPatterson.KPTraceSplitAverageCentre
import Langlands.Covering.KazhdanPatterson.KPTraceRestrictedTest

/-! # Factorization of split central averages for product tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.kpTraceCentreCoordinates

open Filter Function _root_.MeasureTheory _root_.Topology
open scoped RestrictedProduct Classical

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H]
  (q : (Πʳ i, [G i, K i]) →* H)
  (hc : ∀ x, q x ∈ Subgroup.center H ↔ ∀ i, x i ∈ Subgroup.center (G i))
  {P M : Type*} [TopologicalSpace H] [CommGroup P] [TopologicalSpace P]
  [Group M] [TopologicalSpace M] (e : H ≃ₜ* P × M)

local notation "Z" => fun i => Subgroup.center (G i)
local notation "ZH" => Subgroup.center H
local notation "ZM" => Subgroup.center M

/-- The restriction of a character of the quotient centre to one local centre. -/
def restriction (ω : ZM →* ℂˣ) (i : ι) : Z i →* ℂˣ :=
  (ω.comp (kpTraceCentreSnd e)).comp (single q hc i)

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, MeasurableSpace (Subgroup.center (G i))] [∀ i, BorelSpace (Subgroup.center (G i))]
  [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H] [LocallyCompactSpace H]
  [IsTopologicalGroup P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [IsTopologicalGroup M] [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [MeasurableSpace P] [BorelSpace P] [MeasurableSpace (Subgroup.center M)]
  [BorelSpace (Subgroup.center M)] [MeasurableSpace (Subgroup.center H)]
  [BorelSpace (Subgroup.center H)]
  (α : Measure P) [α.IsHaarMeasure] [α.IsMulRightInvariant]
  (ν : Measure (Subgroup.center M)) [ν.IsHaarMeasure]
  (m : ∀ i, Measure (Subgroup.center (G i))) [∀ i, (m i).IsHaarMeasure]

omit [∀ i, SecondCountableTopology (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, MeasurableSpace (Subgroup.center (G i))] [∀ i, BorelSpace (Subgroup.center (G i))] in
private theorem closed_local (i : ι) : IsClosed (Z i : Set (G i)) := by
  rw [Subgroup.coe_center, ← Set.centralizer_univ]
  exact Set.isClosed_centralizer _

set_option maxHeartbeats 800000 in
/-- A central average of a pure product is a product of local central averages times
one global reference integral. The local central measures give mass one to the local
reference functions. -/
theorem split_product (hq : Continuous q) (hs : Surjective q) (ω : ZM →* ℂˣ) (hω : Continuous ω)
    {b : ∀ i, Z i → ℂ} (hb : ∀ i, Continuous (b i)) (hbK : ∀ i, HasCompactSupport (b i))
    (hb1 : ∀ i, ∫ z, b i z ∂m i = 1)
    {B : ZH → ℂ} (hB : Continuous B) (hBK : HasCompactSupport B)
    (hBe : ∀ (y : ∀ i, Z i) (hy : ∀ᶠ i in cofinite, (y i).val ∈ K i),
      B (lift q hc y hy) = ∏ᶠ i, b i (y i))
    {k : H → ℂ} (hk : Continuous k) (hkK : HasCompactSupport k)
    {f : ∀ i, G i → ℂ} (hf : ∀ i, Continuous (f i)) (hfK : ∀ i, HasCompactSupport (f i))
    (hf1 : ∀ᶠ i in cofinite, ∀ g ∈ K i, f i g = 1)
    (hke : ∀ x, k (q x) = ∏ᶠ i, f i (x i))
    (ht : ∀ᶠ i in cofinite, ∀ g ∈ K i, ∀ z : Z i,
      f i (z.val * g) * (restriction q hc e ω i z : ℂ) = b i z)
    (x : Πʳ i, [G i, K i]) :
    centerAverage ν ω (kpTraceSplitAverage e α k) (e (q x)).2 =
      (∏ᶠ i, centerAverage (m i) (restriction q hc e ω i) (f i) (x i)) *
        ∫ z, B z ∂kpTraceSplitCentreMeasure e α ν := by
  let : ∀ i, CommGroup (Z i) := fun i =>
    { (inferInstance : Group (Z i)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }
  let : ∀ i, LocallyCompactSpace (Z i) := fun i => (closed_local i).locallyCompactSpace
  let : ∀ i, SecondCountableTopology (Z i) := fun i => TopologicalSpace.Subtype.secondCountableTopology _
  let ψ := ω.comp (kpTraceCentreSnd e)
  have hψ : Continuous ψ := hω.comp ((e.continuous.comp continuous_subtype_val).snd.subtype_mk _)
  let φ := fun i (z : Z i) => f i (z.val * x i)
  have hd (i : ι) : IsClosedEmbedding (fun z : Z i => z.val * x i) :=
    (Homeomorph.mulRight (x i)).isClosedEmbedding.comp (closed_local i).isClosedEmbedding_subtypeVal
  let S := (eventually_cofinite.mp (ht.and x.eventually)).toFinset
  have hS (i : ι) (hi : i ∉ S) (z : Z i) : φ i z * (restriction q hc e ω i z : ℂ) = b i z := by
    have he := not_not.mp (mt (eventually_cofinite.mp (ht.and x.eventually)).mem_toFinset.mpr hi)
    exact he.1 _ he.2 z
  refine kpTraceSplitAverage_central_product e α ν ω hω hk hkK (q x) hB hBK m S
    (continuous_translation q hc hq S) (restriction q hc e ω)
    (fun i => hψ.comp (continuous_single q hc hq i)) (φ := φ)
    (fun i => (hf i).comp (hd i).continuous) (fun i => (hfK i).comp_isClosedEmbedding (hd i))
    hb hbK hb1 hS ?_
  intro z
  obtain ⟨y,hy,rfl⟩ := exists_lift q hc hs z
  refine ⟨y, ?_, fun t => ?_⟩
  · apply eventually_cofinite.mp
    filter_upwards [S.finite_toSet.compl_mem_cofinite, single_tail q hc hq ψ hψ, hy,
      x.eventually, hf1] with i hi hiψ hiy hix hif
    rw [← hS i hi]
    change f i ((y i).val * x i) * (ψ (single q hc i (y i)) : ℂ) = 1
    rw [hiψ _ hiy, hif _ ((K i).mul_mem hiy hix), Units.val_one, one_mul]
  · intro y' w
    obtain ⟨hy',hw⟩ := translate q hc S t y hy
    have hw' : w = lift q hc y' hy' := hw
    obtain ⟨hψf,hψe⟩ := character_product q hc hq ψ hψ y' hy'
    let u : Πʳ i, [G i, K i] := ⟨fun i => (y' i).val, hy'⟩
    rw [hw']
    refine ⟨kpTraceRestrictedTest.finite hf1 (u * x), hψf, ?_, hψe, hBe _ _⟩
    change k (q u * q x) = _
    rw [← map_mul, hke]
    rfl

end Langlands.KazhdanPatterson.kpTraceCentreCoordinates
