import Langlands.Covering.KazhdanPatterson.KPFixedCentreSummandWeight

/-! # Compression traces in open product coordinates -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open private kpWeight_eq_compression from Langlands.Covering.KazhdanPatterson.KPFixedCentreSummandWeight

variable {G P M D : Type}
  [Group G] [TopologicalSpace G]
  [Group P] [TopologicalSpace P] [MeasurableSpace P]
  [Group M] [TopologicalSpace M] [MeasurableSpace M]
  [Group D] [MeasurableSpace D]
  (e : G ≃ₜ* P × M) (α : Measure P) (μ : Measure M) (β : D →* G) (δ : Measure D)
  {Γ : Subgroup M} (t : KPTraceCentralTest Γ)

/-- A single normalization converts block integrals to compression traces
for all tests with the indicated central measure. -/
def IsKPCompressionScale (c d : ℂ) : Prop :=
  ∀ s : KPTraceCentralTest Γ, t.μ = s.μ →
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Representation ℂ M H) (T : H →L[ℂ] H), IsKPCutIntegral s μ π T →
  ∀ (X : Submodule ℂ H) [CompleteSpace X] (R : M →* (X →L[ℂ] X)),
    (∀ g (x : X), (R g x : H) = π g x) → (∀ x, Continuous fun g => R g x) →
    (∀ z : Subgroup.center M, ∀ x, R z.val x = (s.ω z : ℂ) • x) →
  ∀ k : G → ℂ, Continuous k → HasCompactSupport k → (∀ g, g ∉ β.range → k g = 0) →
    s.f = kpTraceNormalizedSplit e α c k →
  ∀ a : ℂ, HasKPBlockTrace (fun x => ∫ y, k (β y) • R (e (β y)).2 x ∂δ) a →
    IsTraceClass (orthogonalCompression X T) ∧ operatorTrace (orthogonalCompression X T) = d * a

section Existence
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup P] [LocallyCompactSpace P] [SecondCountableTopology P] [BorelSpace P]
  [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [BorelSpace M]
  [TopologicalSpace D] [IsTopologicalGroup D] [BorelSpace D]
  [α.IsHaarMeasure] [μ.IsHaarMeasure] [δ.IsHaarMeasure]
  [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center M))]

/-- The scale is independent of the summand and the test, including the
choice of a cutoff for the central lattice. -/
theorem exists_kpCompressionScale (hb : Continuous β) (ho : IsOpenMap β)
    (hf : (β.ker : Set D).Finite) (c : ℂ) (hc : c ≠ 0) :
    ∃ d : ℂ, d ≠ 0 ∧ IsKPCompressionScale e α μ β δ t c d := by
  obtain ⟨η,hη,hmap⟩ := exists_kpOpenRangeHaar β δ hb ho hf
  let d := kpSplitActionScale e α μ t η c
  refine ⟨d,kpSplitActionScale_ne_zero e α μ t η hc,?_⟩
  intro s hm H _ _ _ π T hT X hX R hr hR hω k hk hK hz hs a ha
  obtain ⟨U,hU,hu,htr⟩ := ha.smul d
  have he : orthogonalCompression X T = U := by
    ext1 x
    have hz' (z : Subgroup.center M) (g : M) : R (z.val * g) x = (s.ω z : ℂ) • R g x := by
      rw [map_mul]
      exact hω z _
    rw [kpCut_orthogonalCompression hT hr, hU, s.integral_normalizedSplit e α μ β δ η hb hmap c
      hk hK hz hs (fun g => R g x) (hR x) hz', ← kpSplitActionScale_congr e α μ t η c s hm]
  rw [he]
  exact ⟨hu,htr⟩

end Existence

theorem IsKPCompressionScale.weight {c d : ℂ} (h : IsKPCompressionScale e α μ β δ t c d)
    {s : KPTraceCentralTest Γ} (hm : t.μ = s.μ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : Representation ℂ M H} {T : H →L[ℂ] H} (hT : IsKPCutIntegral s μ π T)
    {B : Set (Submodule ℂ H)} {X : Submodule ℂ H} (hx : X ∈ B) [CompleteSpace X]
    (R : M →* (X →L[ℂ] X)) (hr : ∀ g (x : X), (R g x : H) = π g x)
    (hR : ∀ x, Continuous fun g => R g x)
    (hω : ∀ z : Subgroup.center M, ∀ x, R z.val x = (s.ω z : ℂ) • x)
    {k : G → ℂ} (hk : Continuous k) (hK : HasCompactSupport k) (hz : ∀ g, g ∉ β.range → k g = 0)
    (hs : s.f = kpTraceNormalizedSplit e α c k)
    {a : ℂ} (ha : HasKPBlockTrace (fun x => ∫ y, k (β y) • R (e (β y)).2 x ∂δ) a) :
    kpDiscreteTraceWeight B T X = d * a := by
  rw [kpWeight_eq_compression hx]
  exact (h s hm π T hT X R hr hR hω k hk hK hz hs a ha).2

end Langlands.KazhdanPatterson
