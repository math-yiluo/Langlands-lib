import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitCutoffStages
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Global.LeftCosetPeriodizationUnfolding
import Langlands.TraceFormula.TwistedGeometricUnfolding

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped Classical CompactlySupported Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open private finite_twistedSupport from Langlands.TraceFormula.TwistedGeometricUnfolding

variable {G : Type*} [Group G] (Γ Z : Subgroup G)

/-- Sum the orbital function along the rational classes of its stabilizer. -/
def rationalOrbitSeries (f : LeftQuotient Z → ℂ) : LeftQuotient Γ → ℂ :=
  LeftCosetSpace.periodization (Γ ⊓ Z) Γ (fun g => f (leftQuotientMap Z g))

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G]

omit [SecondCountableTopology G] in
theorem compact_cutoffOrbit_support (hΓ : IsDiscrete (Γ : Set G)) (δ : Γ)
    (hZ : ∀ x, x ∈ Z ↔ x⁻¹ * δ.val * x = δ.val) (u : C_c(G, ℂ))
    {f : LeftQuotient Z → ℂ} (hf : ∀ g, f (leftQuotientMap Z g) = u (g⁻¹ * δ.val * g))
    {C : Set (LeftQuotient Γ)} (hC : IsCompact C) :
    ∃ T : Set (LeftQuotient (Γ ⊓ Z)), IsCompact T ∧ Function.support (cutoffOrbit Γ Z C f) ⊆ T := by
  let : DiscreteTopology Γ := SetLike.isDiscrete_iff_discreteTopology.mp hΓ
  obtain ⟨S,hS,hSC⟩ := leftQuotient_exists_isCompact_image Γ (Γ.isClosed_of_isDiscrete hΓ) hC
  let A : Set (↥Γ) := {a | (∃ y ∈ S, u (y⁻¹ * a.val * y) ≠ 0) ∧
    ∃ x : Γ, x.val⁻¹ * δ.val * x.val = a.val}
  have hA : A.Finite := (finite_twistedSupport Γ (MonoidHom.id G) continuous_id u hS).subset
    (fun _ h => h.1)
  let := hA.fintype
  choose r hr using fun a : A => a.property.2
  let D := Set.range fun a : A => (r a).val
  have hD : IsCompact D := (Set.finite_range _).isCompact
  refine ⟨leftQuotientMap (Γ ⊓ Z) '' (D * S), (hD.mul hS).image
    (LeftCosetSpace.continuous_mk _), ?_⟩
  intro p hp
  obtain ⟨g,rfl⟩ := Quotient.exists_rep p
  change cutoffOrbit Γ Z C f (leftQuotientMap (Γ ⊓ Z) g) ≠ 0 at hp
  rw [cutoffOrbit_mk, hf] at hp
  have hg : leftQuotientMap Γ g ∈ C := by
    by_contra hn
    exact hp (Set.indicator_of_notMem hn _)
  rw [Set.indicator_of_mem hg] at hp
  rw [← hSC] at hg
  obtain ⟨y,hy,hey⟩ := hg
  let x : Γ := ⟨g * y⁻¹,(LeftCosetSpace.mk_eq_mk_iff Γ y g).mp hey⟩
  have he : g = x.val * y := (inv_mul_cancel_right g y).symm
  let a : A := ⟨x⁻¹ * δ * x, ⟨y,hy,by
    change u (y⁻¹ * (x.val⁻¹ * δ.val * x.val) * y) ≠ 0
    rw [he, mul_inv_rev] at hp
    simpa only [mul_assoc] using hp⟩, x,rfl⟩
  have hx : x.val * (r a).val⁻¹ ∈ Z := by
    apply (hZ _).mpr
    have hr' : (r a).val⁻¹ * δ.val * (r a).val = x.val⁻¹ * δ.val * x.val := hr a
    calc
      _ = (r a).val * (x.val⁻¹ * δ.val * x.val) * (r a).val⁻¹ := by group
      _ = δ.val := by rw [← hr']; group
  refine ⟨(r a).val * y, mul_mem_mul (mem_range_self a) hy, ?_⟩
  apply (LeftCosetSpace.mk_eq_mk_iff (Γ ⊓ Z) _ g).mpr
  rw [he, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  exact ⟨Γ.mul_mem x.property (Γ.inv_mem (r a).property), hx⟩

variable [MeasurableSpace G] [BorelSpace G]
  [mΓ : MeasurableSpace (LeftQuotient Γ)] [bΓ : BorelSpace (LeftQuotient Γ)]
  [mL : MeasurableSpace (LeftQuotient (Γ ⊓ Z))] [bL : BorelSpace (LeftQuotient (Γ ⊓ Z))]

theorem integrable_cutoffOrbit (hΓ : IsDiscrete (Γ : Set G)) (δ : Γ)
    (hZ : ∀ x, x ∈ Z ↔ x⁻¹ * δ.val * x = δ.val) (u : C_c(G, ℂ))
    {f : LeftQuotient Z → ℂ} (hf : ∀ g, f (leftQuotientMap Z g) = u (g⁻¹ * δ.val * g))
    {C : Set (LeftQuotient Γ)} (hC : IsCompact C)
    (νL : Measure (LeftQuotient (Γ ⊓ Z))) [IsFiniteMeasureOnCompacts νL] :
    Integrable (cutoffOrbit Γ Z C f) νL := by
  let : T2Space (LeftQuotient Γ) := leftQuotient_t2Space _ (Γ.isClosed_of_isDiscrete hΓ)
  let : MeasurableSpace (LeftQuotient Z) := borel _
  let : BorelSpace (LeftQuotient Z) := ⟨rfl⟩
  have hc : Continuous f := by
    apply (LeftCosetSpace.continuous_iff Z).mpr
    rw [show f ∘ LeftCosetSpace.mk Z = fun g => u (g⁻¹ * δ.val * g) from funext hf]
    exact u.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  obtain ⟨T,hT,hsub⟩ := compact_cutoffOrbit_support Γ Z hΓ δ hZ u hf hC
  apply (integrableOn_iff_integrable_of_support_subset hsub).mp
  apply Measure.integrableOn_of_bounded hT.measure_lt_top.ne
    (measurable_cutoffOrbit Γ Z hΓ hC.measurableSet hc.measurable).aestronglyMeasurable
    (M := ‖u.toBoundedContinuousFunction‖)
  refine Filter.Eventually.of_forall fun p => ?_
  obtain ⟨g,rfl⟩ := Quotient.exists_rep p
  change ‖cutoffOrbit Γ Z C f (leftQuotientMap (Γ ⊓ Z) g)‖ ≤ _
  rw [cutoffOrbit_mk, hf]
  by_cases hg : leftQuotientMap Γ g ∈ C
  · rw [Set.indicator_of_mem hg]
    exact u.toBoundedContinuousFunction.norm_coe_le_norm _
  · rw [Set.indicator_of_notMem hg, norm_zero]
    exact norm_nonneg _

/-- Unfold one conjugacy class on a compact cutoff, using a compatible measure
on each discrete quotient. -/
theorem integral_rationalOrbitSeries (hΓ : IsDiscrete (Γ : Set G))
    {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    {νΓ : Measure (LeftQuotient Γ)} {νL : Measure (LeftQuotient (Γ ⊓ Z))}
    (hνΓ : IsCompatible Γ μG Measure.count νΓ)
    (hνL : IsCompatible (Γ ⊓ Z) μG Measure.count νL)
    (δ : Γ) (hZ : ∀ x, x ∈ Z ↔ x⁻¹ * δ.val * x = δ.val) (u : C_c(G, ℂ))
    {f : LeftQuotient Z → ℂ} (hf : ∀ g, f (leftQuotientMap Z g) = u (g⁻¹ * δ.val * g))
    {C : Set (LeftQuotient Γ)} (hC : IsCompact C) :
    IntegrableOn (rationalOrbitSeries Γ Z f) C νΓ ∧
    (∫ p in C, rationalOrbitSeries Γ Z f p ∂νΓ) = ∫ p, cutoffOrbit Γ Z C f p ∂νL := by
  let : PolishSpace G := polishSpace_of_locallyCompact_group G
  have hL : IsDiscrete ((Γ ⊓ Z : Subgroup G) : Set G) := hΓ.mono inf_le_left
  have eΓ := bΓ.measurable_eq.trans (LeftCosetSpace.discreteQuotientBorelSpace Γ hΓ).measurable_eq.symm
  have eL := bL.measurable_eq.trans (LeftCosetSpace.discreteQuotientBorelSpace _ hL).measurable_eq.symm
  subst mΓ mL
  have := LeftCosetSpace.isFiniteMeasureOnCompacts_count Γ hΓ
  have := LeftCosetSpace.isFiniteMeasureOnCompacts_count _ hL
  have : (Measure.count : Measure Γ).IsOpenPosMeasure := ⟨fun _ _ h => Measure.count_ne_zero h⟩
  have : (Measure.count : Measure (Γ ⊓ Z : Subgroup G)).IsOpenPosMeasure :=
    ⟨fun _ _ h => Measure.count_ne_zero h⟩
  have e₁ := hνΓ.unique (Γ.isClosed_of_isDiscrete hΓ)
    (LeftCosetSpace.discreteQuotientMeasure_isCompatible Γ hΓ μG (NeZero.ne _))
  have e₂ := hνL.unique ((Γ ⊓ Z : Subgroup G).isClosed_of_isDiscrete hL)
    (LeftCosetSpace.discreteQuotientMeasure_isCompatible _ hL μG (NeZero.ne _))
  subst νΓ νL
  let : T2Space (LeftQuotient Γ) := leftQuotient_t2Space _ (Γ.isClosed_of_isDiscrete hΓ)
  have := hνL.regular
  let v := cutoffOrbit Γ Z C f
  let V := fun g => v (leftQuotientMap (Γ ⊓ Z) g)
  have hV : Measurable V := by
    have eq : V = (leftQuotientMap Γ ⁻¹' C).indicator (fun g => u (g⁻¹ * δ.val * g)) := by
      funext g
      change cutoffOrbit Γ Z C f (leftQuotientMap (Γ ⊓ Z) g) = _
      rw [cutoffOrbit_mk, hf]
      rfl
    rw [eq]
    exact (u.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id)).measurable.indicator
      (hC.measurableSet.preimage (LeftCosetSpace.continuous_mk Γ).measurable)
  have hinv : ∀ l ∈ (Γ ⊓ Z : Subgroup G), ∀ x, V (l * x) = V x := fun l hl x =>
    congrArg v (LeftCosetSpace.mk_subgroup_mul _ ⟨l,hl⟩ x)
  have hv : (fun p : LeftQuotient (Γ ⊓ Z) => V p.out) = v :=
    funext fun p => congrArg v (Quotient.out_eq p)
  have he : LeftCosetSpace.periodization (Γ ⊓ Z) Γ V = C.indicator (rationalOrbitSeries Γ Z f) := by
    funext p
    unfold LeftCosetSpace.periodization V v
    have hmk (a : Γ) : leftQuotientMap Γ (a.val * p.out) = p :=
      (LeftCosetSpace.mk_subgroup_mul Γ a _).trans (Quotient.out_eq _)
    simp only [cutoffOrbit_mk, hmk]
    by_cases hp : p ∈ C
    · simp only [Set.indicator_of_mem hp]; rfl
    · simp only [Set.indicator_of_notMem hp, tsum_zero]
  have hi := integrable_cutoffOrbit Γ Z hΓ δ hZ u hf hC
    (LeftCosetSpace.discreteQuotientMeasure _ hL μG)
  have hun := LeftCosetSpace.integral_periodization_eq (Γ ⊓ Z) Γ inf_le_left hΓ μG hV hinv
    (by rw [hv]; exact hi)
  rw [he, hv, integrable_indicator_iff hC.measurableSet, integral_indicator hC.measurableSet] at hun
  exact hun

end Langlands.KazhdanPatterson.RankTwoMoments
