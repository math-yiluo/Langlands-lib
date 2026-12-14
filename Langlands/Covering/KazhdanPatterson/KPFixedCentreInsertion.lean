import Langlands.Covering.KazhdanPatterson.KPFixedCentreCutTranslate
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTestDescent

/-! # Replacing a single factor of a product test -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open MeasureTheory Filter
open scoped Classical RestrictedProduct CompactlySupported

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
  {p : (Πʳ i, [G i, K i]) →* H}
local notation "P" => Πʳ i, [G i, K i]

/-- Single-place insertion followed by the map to the global group. -/
def kpTestInsertion (hp : Continuous p) (i : ι) : C(G i, H) where
  toFun x := p (RestrictedProduct.mulSingle K i x)
  continuous_toFun := by
    apply hp.comp
    let S : Set ι := {i}ᶜ
    let f : G i → Πʳ j, [G j, K j]_[Filter.principal S] :=
      fun g => ⟨Pi.mulSingle i g, fun j hj => by
        have hji : j ≠ i := hj
        simp [Pi.mulSingle_eq_of_ne hji]⟩
    have hf : Continuous f :=
      RestrictedProduct.continuous_rng_of_principal.mpr (_root_.continuous_mulSingle i)
    have hS : Filter.cofinite ≤ Filter.principal S := by simp [S]
    exact (RestrictedProduct.continuous_inclusion hS).comp hf

/-- Product formula on tuples integral outside sufficiently large finite sets. -/
def HasKPTestProduct (p : (Πʳ i, [G i, K i]) →* H) (F : H → ℂ) (f : ∀ i, G i → ℂ) : Prop :=
  ∀ᶠ S : Finset ι in atTop, ∀ g : P, (∀ i ∉ S, g i ∈ K i) → F (p g) = ∏ i ∈ S, f i (g i)

namespace HasKPTestProduct
variable {F F' : H → ℂ} {f f' : ∀ i, G i → ℂ}

omit [TopologicalSpace H] in
theorem of_restricted {ω : ∀ i, Subgroup.center (G i) →* ℂˣ} (hf : IsKPRestrictedTest K ω f)
    (he : ∀ g, F (p g) = kpRestrictedTest K f g) : HasKPTestProduct p F f := by
  filter_upwards [hf.product] with S hS g hg
  exact (he g).trans (hS g hg)

omit [∀ i, TopologicalSpace (G i)] [TopologicalSpace H] in
theorem unique (hp : Function.Surjective p) (h : HasKPTestProduct p F f)
    (h' : HasKPTestProduct p F' f) : F = F' := by
  funext x
  obtain ⟨g, rfl⟩ := hp x
  have ht := eventually_cofinite.mp g.property
  obtain ⟨S, hS, hS', he⟩ := (h.and (h'.and (eventually_ge_atTop ht.toFinset))).exists
  have hg (i : ι) (hi : i ∉ S) : g i ∈ K i :=
    of_not_not fun hn => hi (he (ht.mem_toFinset.mpr hn))
  exact (hS g hg).trans (hS' g hg).symm

variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} {t s : KPTraceCentralTest Γ}
  (hp : Continuous p) (i : ι) [T2Space (G i)] [SecondCountableTopology (G i)]
  [MeasurableSpace (G i)] [BorelSpace (G i)]
  (η : Measure (G i)) [IsFiniteMeasureOnCompacts η] [SFinite η] (a : C_c(G i, ℂ))
  (hoff : ∀ k, k ≠ i → f' k = f k)
  (hon : ∀ y, f' i y = ∫ x, a x * f i (x⁻¹ * y) ∂η)

include hoff hon in
/-- A local convolution changes only the corresponding factor of the full test. -/
theorem translate (h : HasKPTestProduct p t.full f) :
    HasKPTestProduct p (t.translate η (kpTestInsertion hp i) a).full f' := by
  filter_upwards [h, eventually_ge_atTop ({i} : Finset ι)] with S hS hSi g hg
  have hi : i ∈ S := hSi (Finset.mem_singleton_self _)
  rw [KPTraceCentralTest.translate_full, ← Finset.mul_prod_erase _ _ hi, hon, ← integral_mul_const]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  let u := RestrictedProduct.mulSingle K i x
  have hu (k : ι) (hk : k ≠ i) : (u⁻¹ * g) k = g k := by
    change (Pi.mulSingle i x k)⁻¹ * g k = g k
    simp [Pi.mulSingle_eq_of_ne hk]
  have he : (kpTestInsertion hp i x)⁻¹ * p g = p (u⁻¹ * g) := by rw [map_mul, map_inv]; rfl
  rw [he, hS _ (fun k hk => by rw [hu k (fun e => hk (e.symm ▸ hi))]; exact hg k hk),
    ← Finset.mul_prod_erase _ _ hi, mul_assoc]
  have hui : (u⁻¹ * g) i = x⁻¹ * g i := by
    change (Pi.mulSingle i x i)⁻¹ * g i = _
    rw [Pi.mulSingle_eq_same]
  rw [hui]
  congr 2
  exact Finset.prod_congr rfl fun k hk => by
    have hki := (Finset.mem_erase.mp hk).1
    rw [hu k hki, hoff k hki]

include hoff hon in
/-- A single-place replacement acts by the corresponding local operator on the left,
regardless of the representatives used to realize the two full tests. -/
theorem action (hsur : Function.Surjective p) (ht : HasKPTestProduct p t.full f)
    (hs : HasKPTestProduct p s.full f') (hω : t.ω = s.ω) (hm : t.μ = s.μ)
    [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center H))]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : H →* (E →L[ℂ] E)) (hc : ∀ y, Continuous fun g => R g y)
    (hΓ : ∀ z : Subgroup.center H, z.val ∈ Γ → ∀ y, R z.val y = y)
    (dg : Measure H) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] (y : E) :
    (∫ g, s.cut g • R g y ∂dg) = ∫ x, a x • R (kpTestInsertion hp i x)
      (∫ g, t.cut g • R g y ∂dg) ∂η := by
  let r : Representation ℂ H E :=
    { toFun g := (R g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro x y; rw [map_mul]; rfl }
  let b := t.translate η (kpTestInsertion hp i) a
  have he : b.full = s.full := (ht.translate hp i η a hoff hon).unique hsur hs
  have : b.μ.IsHaarMeasure := inferInstanceAs t.μ.IsHaarMeasure
  refine Eq.trans ?_ (t.translate_action η (kpTestInsertion hp i) a dg R hc y)
  exact (b.integral_cut_eq_of_full_eq r (fun g => (R g).continuous) hc hΓ dg s hω hm he y).symm

end HasKPTestProduct
end Langlands.KazhdanPatterson
