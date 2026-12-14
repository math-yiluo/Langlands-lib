import Langlands.Covering.KazhdanPatterson.KPFixedCentreRightTranslate
import Langlands.Global.AdelicConstantTermAverage

/-! # Right insertion at a compact open level -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Filter Set HarmonicAnalysis Hecke Hecke.HeckeAlgebra
open scoped Pointwise CompactlySupported RestrictedProduct Classical

/-- Right convolution in the variable of the right-hand test. The left factor can be a
full central average with noncompact support. -/
def kpRightConvolution {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (b a : G → ℂ) (g : G) : ℂ := ∫ x, a x * b (g * x⁻¹) ∂μ

section Local
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure (Subgroup.center G)) [IsFiniteMeasureOnCompacts ν]
  (ω : Subgroup.center G →* ℂˣ) (hω : Continuous ω)
local notation "Z" => Subgroup.center G

variable [μ.IsMulRightInvariant]

include hω in
theorem centerAverage_convolution_right (a b : SchwartzBruhat G) (g : G) :
    centerAverage ν ω (TestFunction.convolution μ b a) g =
      kpRightConvolution μ (centerAverage ν ω b) a g := by
  have hZ : IsClosed (Z : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : SecondCountableTopology Z := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SigmaFinite ν := by infer_instance
  let I := fun (z : Z) (x : G) => a x * b (z.val * (g * x⁻¹)) * (ω z : ℂ)
  have hI : Continuous (Function.uncurry I) :=
    ((a.continuous.comp continuous_snd).mul (b.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.mul continuous_snd.inv)))).mul
      (Units.continuous_val.comp (hω.comp continuous_fst))
  have hs : HasCompactSupport (Function.uncurry I) := by
    have hK := (b.hasCompactSupport.isCompact.mul a.hasCompactSupport.isCompact).mul
      (isCompact_singleton (x := g⁻¹))
    apply HasCompactSupport.of_support_subset_isCompact
      ((hZ.isClosedEmbedding_subtypeVal.isCompact_preimage hK).prod a.hasCompactSupport.isCompact)
    rintro ⟨z,x⟩ h
    have ha : a x ≠ 0 := fun h0 => h (by simp [I, h0])
    have hb : b (z.val * (g * x⁻¹)) ≠ 0 := fun h0 => h (by simp [I, h0])
    exact ⟨⟨z.val * g, ⟨_, subset_closure hb, x, subset_closure ha, by simp only [mul_assoc, inv_mul_cancel, mul_one]⟩,
      g⁻¹, rfl, mul_inv_cancel_right _ _⟩, subset_closure ha⟩
  have he := integral_integral_swap (μ := ν) (ν := μ) (f := I)
    (hI.integrable_of_hasCompactSupport hs)
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    unfold I
    rw [integral_mul_const]
    have : μ.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μ
    change (∫ y, b y * a (y⁻¹ * (z.val * g)) ∂μ) * _ = _
    rw [← integral_mul_left_eq_self (fun y => b y * a (y⁻¹ * (z.val * g))) (z.val * g),
      ← integral_inv_eq_self (fun x => b (z.val * g * x) * a ((z.val * g * x)⁻¹ * (z.val * g))) μ]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, mul_comm (b _)]
  · apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [centerAverage, ← integral_const_mul]
    simp only [I, mul_assoc]

include hω in
theorem kpFullLevel_replace_right (J : OpenSubgroup G) (hJ : IsCompact (J : Set G))
    (a : SchwartzBruhat G) (ha : ∀ k : J, ∀ x, a ((k : G) * x) = a x) (g : G) :
    centerAverage ν ω a g = kpRightConvolution μ (kpFullLevel μ ν ω J hJ) a g := by
  have he : TestFunction.convolution μ (normalizedIndicator μ J hJ) a = a :=
    normalizedIndicator_mul_of_leftInvariant μ J hJ a ha
  simpa only [he, kpFullLevel] using centerAverage_convolution_right μ ν ω hω a (normalizedIndicator μ J hJ) g
end Local

section Insertion
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
  {p : (Πʳ i, [G i, K i]) →* H}
namespace HasKPTestProduct
variable {f f' : ∀ i, G i → ℂ}

variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} {t s : KPTraceCentralTest Γ}
  (hp : Continuous p) (i : ι) [T2Space (G i)] [SecondCountableTopology (G i)]
  [MeasurableSpace (G i)] [BorelSpace (G i)]
  (η : Measure (G i)) [IsFiniteMeasureOnCompacts η] [SFinite η] (a : C_c(G i, ℂ))
  (hoff : ∀ k, k ≠ i → f' k = f k)
  (hon : ∀ y, f' i y = kpRightConvolution η (f i) a y)

include hoff hon in
/-- A right convolution changes only the corresponding factor of the full test. -/
theorem rightTranslate (h : HasKPTestProduct p t.full f) :
    HasKPTestProduct p (t.rightTranslate η (kpTestInsertion hp i) a).full f' := by
  filter_upwards [h, eventually_ge_atTop ({i} : Finset ι)] with S hS hSi g hg
  have hi : i ∈ S := hSi (Finset.mem_singleton_self _)
  rw [KPTraceCentralTest.rightTranslate_full, ← Finset.mul_prod_erase _ _ hi, hon, kpRightConvolution, ← integral_mul_const]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  let u := RestrictedProduct.mulSingle K i x
  have hu (k : ι) (hk : k ≠ i) : (g * u⁻¹) k = g k := by
    change g k * (Pi.mulSingle i x k)⁻¹ = g k
    simp [Pi.mulSingle_eq_of_ne hk]
  have he : p g * (kpTestInsertion hp i x)⁻¹ = p (g * u⁻¹) := by rw [map_mul, map_inv]; rfl
  rw [he, hS _ (fun k hk => by rw [hu k (fun e => hk (e.symm ▸ hi))]; exact hg k hk),
    ← Finset.mul_prod_erase _ _ hi, mul_assoc]
  have hui : (g * u⁻¹) i = g i * x⁻¹ := by
    change g i * (Pi.mulSingle i x i)⁻¹ = _
    rw [Pi.mulSingle_eq_same]
  rw [hui]
  congr 2
  exact Finset.prod_congr rfl fun k hk => by
    have hki := (Finset.mem_erase.mp hk).1
    rw [hu k hki, hoff k hki]

include hoff hon in
/-- A single-place replacement acts by the corresponding local operator on the right,
regardless of the representatives used to realize the two full tests. -/
theorem right_action (hsur : Function.Surjective p) (ht : HasKPTestProduct p t.full f)
    (hs : HasKPTestProduct p s.full f') (hω : t.ω = s.ω) (hm : t.μ = s.μ)
    [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center H))]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : H →* (E →L[ℂ] E)) (hc : ∀ y, Continuous fun g => R g y)
    (hΓ : ∀ z : Subgroup.center H, z.val ∈ Γ → ∀ y, R z.val y = y)
    (dg : Measure H) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] (y : E) :
    (∫ g, s.cut g • R g y ∂dg) = ∫ x, a x •
      (∫ g, t.cut g • R g (R (kpTestInsertion hp i x) y) ∂dg) ∂η := by
  let r : Representation ℂ H E :=
    { toFun g := (R g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro x y; rw [map_mul]; rfl }
  let b := t.rightTranslate η (kpTestInsertion hp i) a
  have he : b.full = s.full := (ht.rightTranslate hp i η a hoff hon).unique hsur hs
  have : b.μ.IsHaarMeasure := inferInstanceAs t.μ.IsHaarMeasure
  refine Eq.trans ?_ (t.rightTranslate_action η (kpTestInsertion hp i) a dg R hc y)
  exact (b.integral_cut_eq_of_full_eq r (fun g => (R g).continuous) hc hΓ dg s hω hm he y).symm

end HasKPTestProduct
end Insertion

section Global
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
  {p : (Πʳ i, [G i, K i]) →* H} [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} {t s : KPTraceCentralTest Γ} {f f' : ∀ i, G i → ℂ}
  (hp : Continuous p) (i : ι) [IsTopologicalGroup (G i)] [T2Space (G i)]
  [LocallyCompactSpace (G i)] [SecondCountableTopology (G i)]
  [MeasurableSpace (G i)] [BorelSpace (G i)]
  (μ : Measure (G i)) [μ.IsHaarMeasure] (ν : Measure (Subgroup.center (G i)))
  [IsFiniteMeasureOnCompacts ν] (ω : Subgroup.center (G i) →* ℂˣ) (hω : Continuous ω)

variable [μ.IsMulRightInvariant]

include hω in
/-- Replace a level factor by the full average of any test invariant on the left at that level. -/
theorem HasKPTestProduct.level_right_action (J : OpenSubgroup (G i)) (hJ : IsCompact (J : Set (G i)))
    (a : SchwartzBruhat (G i)) (ha : ∀ k : J, ∀ x, a ((k : G i) * x) = a x)
    (hoff : ∀ k, k ≠ i → f' k = f k) (h0 : f i = kpFullLevel μ ν ω J hJ)
    (h1 : f' i = centerAverage ν ω a)
    (hsur : Function.Surjective p) (ht : HasKPTestProduct p t.full f)
    (hs : HasKPTestProduct p s.full f') (hΩ : t.ω = s.ω) (hm : t.μ = s.μ)
    [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center H))]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : H →* (E →L[ℂ] E)) (hc : ∀ y, Continuous fun g => R g y)
    (hΓ : ∀ z : Subgroup.center H, z.val ∈ Γ → ∀ y, R z.val y = y)
    (dg : Measure H) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] (y : E) :
    (∫ g, s.cut g • R g y ∂dg) = ∫ x, a x •
      (∫ g, t.cut g • R g (R (kpTestInsertion hp i x) y) ∂dg) ∂μ := by
  let b : C_c(G i, ℂ) := ⟨⟨a, a.continuous⟩, a.hasCompactSupport⟩
  refine ht.right_action hp i μ b hoff ?_ hsur hs hΩ hm R hc hΓ dg y
  intro g
  rw [h0, h1]
  exact kpFullLevel_replace_right μ ν ω hω J hJ a ha g
end Global

end Langlands.KazhdanPatterson
