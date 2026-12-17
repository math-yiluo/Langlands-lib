import Langlands.Covering.KazhdanPatterson.KPTraceSplitDistribution
import Langlands.Covering.KazhdanPatterson.KPTraceTensorConvolution
import Langlands.HarmonicAnalysis.Distribution.AntiGenuineProjection

/-! # Conjugation of restricted tensors with one varying factor -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Filter Function HarmonicAnalysis HarmonicAnalysis.Distribution
open scoped RestrictedProduct
open private split_one from Langlands.Covering.KazhdanPatterson.KPTraceTensorInsertion

section Local
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]

theorem KPTraceEquivariantFamily.scale (d : ℂ) :
    KPTraceEquivariantFamily (fun f : SchwartzBruhat X => d • (f : X → ℂ)) := by
  refine ⟨fun f k y => mul_add d (f y) (k y),fun c f y => mul_left_comm d c (f y),
    fun f => ⟨continuous_const.mul f.continuous, f.hasCompactSupport.comp_left (mul_zero d)⟩,
    fun a => ⟨a, fun _ _ => rfl⟩⟩

set_option maxHeartbeats 650000 in
theorem KPTraceEquivariantFamily.projected {A Y : Type*} [CommGroup A] [Fintype A]
    [Group Y] [TopologicalSpace Y] (j : Y ≃* X) (hj : IsHomeomorph j) (d : ℂ)
    (ι : A →* X) (ε : A →* ℂˣ) (hι : ι.range ≤ Subgroup.center X) :
    KPTraceEquivariantFamily (fun f : SchwartzBruhat X =>
      d • ((antiGenuineProjection ι ε f : X → ℂ) ∘ j)) := by
  let e := j.toEquiv.toHomeomorphOfContinuousOpen hj.continuous hj.isOpenMap
  refine ⟨?_,?_,?_,?_⟩
  · intro f k y
    simp only [map_add, Pi.smul_apply, comp_apply]
    exact mul_add d (antiGenuineProjection ι ε f (j y)) (antiGenuineProjection ι ε k (j y))
  · intro c f y
    simp only [map_smul, Pi.smul_apply, comp_apply]
    exact mul_left_comm d c (antiGenuineProjection ι ε f (j y))
  · intro f
    let u := antiGenuineProjection ι ε f
    have hs : HasCompactSupport (fun y : Y => d * u (e y)) :=
      (u.hasCompactSupport.comp_homeomorph e).comp_left (mul_zero d)
    exact ⟨continuous_const.smul (u.continuous.comp hj.continuous),hs⟩
  · intro a
    refine ⟨j.symm a, fun f y => ?_⟩
    simp only [antiGenuineProjection_pullback_conjugation ι ε hι]
    simp only [Pi.smul_apply,comp_apply,Hecke.TestFunction.pullback_apply,
      conjugationHomeomorph_apply,map_mul,map_inv,j.apply_symm_apply]

end Local

/-- Equivariance passes from a varying local factor to any family of restricted
tensors with that factor at one place and fixed factors elsewhere. -/
def KPTraceEquivariantTensorStatement : Prop :=
  ∀ {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
    {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    (q : (Πʳ i, [G i, K i]) →* H), Surjective q →
    ∀ (i : ι) (u : ∀ w, G w → ℂ) (L : SchwartzBruhat X → G i → ℂ)
    (F : SchwartzBruhat X → H → ℂ), KPTraceEquivariantFamily L →
    (∀ f, kpTraceRestrictedFactors q (update u i (L f)) (F f)) → KPTraceEquivariantFamily F

theorem kpTraceEquivariantTensor : KPTraceEquivariantTensorStatement := by
  intro ι _ G _ _ K H _ _ X _ _ _ q hq i u L F hL hF
  let C := fun z : (Πʳ w, [G w, K w]) => ∏ᶠ w ∈ Set.univ \ {i}, u w (z w)
  have he (f) (z : Πʳ w, [G w, K w]) : F f (q z) = L f (z i) * C z := by
    have hf : HasFiniteMulSupport (fun w => update u i (L f) w (z w)) := by
      apply eventually_cofinite.mp
      filter_upwards [z.eventually,(hF f).level] with w hw h1
      exact h1 _ hw
    rw [(hF f).product, split_one i _ hf, update_self]
    congr 1
    apply finprod_mem_congr rfl
    intro w hw
    rw [update_of_ne (show w ≠ i from hw.2)]
  refine ⟨?_,?_,fun f => ⟨(hF f).cont,(hF f).compact⟩,?_⟩
  · intro f k y
    obtain ⟨z,rfl⟩ := hq y
    rw [he, he, he, hL.1, add_mul]
  · intro d f y
    obtain ⟨z,rfl⟩ := hq y
    rw [he, he, hL.2.1, mul_assoc]
  · intro a
    obtain ⟨b,hb⟩ := hL.2.2.2 a
    let t := RestrictedProduct.mulSingle K i b
    refine ⟨q t, fun f y => ?_⟩
    obtain ⟨z,rfl⟩ := hq y
    rw [← map_inv, ← map_mul, ← map_mul, he, he, hb]
    have ht : (t * z * t⁻¹) i = b * z i * b⁻¹ := by
      simp only [t,RestrictedProduct.mul_apply,RestrictedProduct.inv_apply,
        RestrictedProduct.mulSingle_eq_same]
    rw [ht]
    congr 1
    apply finprod_mem_congr rfl
    intro w hw
    simp only [RestrictedProduct.mul_apply,RestrictedProduct.inv_apply,
      show t w = 1 from RestrictedProduct.mulSingle_eq_of_ne _ _ (show w ≠ i from hw.2),
      one_mul,inv_one,mul_one]

end Langlands.KazhdanPatterson
