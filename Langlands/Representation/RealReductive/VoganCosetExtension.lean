import Mathlib.RepresentationTheory.Coinduced
import Mathlib.Analysis.Complex.Basic

/-! # An intertwiner into coinduction supported on one double coset -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.CompactExtension
open _root_.Representation
universe u v w z
variable {J : Type u} [Group J] {L : Type v} [Group L] {H : Subgroup J}
  {U : Type w} [AddCommGroup U] [Module ℂ U] {V : Type z} [AddCommGroup V] [Module ℂ V]
  (j : L →* J) (ρ : Representation ℂ L U) (θ : Representation ℂ H V)
  (f : U →ₗ[ℂ] V) (hf : ∀ (s : H) (a : L), s.val = j a → ∀ x, f (ρ a x) = θ s (f x))

include hf in
private theorem point_exists (k : J) : ∃ T : U →ₗ[ℂ] V,
    (∀ (s : H) (a : L), k = s.val * j a → ∀ x, T x = θ s (f (ρ a x))) ∧
    ((¬ ∃ (s : H) (a : L), k = s.val * j a) → T = 0) := by
  by_cases h : ∃ (s : H) (a : L), k = s.val * j a
  · obtain ⟨s,a,rfl⟩ := h
    refine ⟨θ s ∘ₗ f ∘ₗ ρ a,?_,fun hn => (hn ⟨s,a,rfl⟩).elim⟩
    intro t b he x
    have hm : (t⁻¹ * s : H).val = j (b * a⁻¹) := by
      rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,inv_mul_eq_iff_eq_mul,
        ← mul_assoc,← he,mul_inv_cancel_right]
    have he' := hf (t⁻¹ * s) (b * a⁻¹) hm (ρ a x)
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel_right] at he'
    rw [LinearMap.comp_apply,LinearMap.comp_apply,he',← Module.End.mul_apply,← map_mul,
      mul_inv_cancel_left]
  · exact ⟨0,fun s a he => (h ⟨s,a,he⟩).elim,fun _ => rfl⟩

private def point (k : J) := (point_exists j ρ θ f hf k).choose

private theorem point_mul (s : H) (a : L) (x : U) :
    point j ρ θ f hf (s.val * j a) x = θ s (f (ρ a x)) :=
  (point_exists j ρ θ f hf _).choose_spec.1 s a rfl x

private theorem point_zero {k : J} (hn : ¬ ∃ (s : H) (a : L), k = s.val * j a) :
    point j ρ θ f hf k = 0 := (point_exists j ρ θ f hf _).choose_spec.2 hn

/-- Lift a map intertwining on the intersection to a coinduced function supported on `H * j(L)`. -/
def cosetLift : U →ₗ[ℂ] coindV H.subtype θ where
  toFun x := ⟨fun k => point j ρ θ f hf k x,by
    intro t k
    change point j ρ θ f hf (t.val * k) x = θ t (point j ρ θ f hf k x)
    by_cases h : ∃ (s : H) (a : L), k = s.val * j a
    · obtain ⟨s,a,rfl⟩ := h
      rw [← mul_assoc,← Subgroup.coe_mul,point_mul,point_mul,map_mul,Module.End.mul_apply]
    · have hn : ¬ ∃ (s : H) (a : L), t.val * k = s.val * j a := by
        rintro ⟨s,a,he⟩
        refine h ⟨t⁻¹ * s,a,?_⟩
        rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,← he,inv_mul_cancel_left]
      rw [point_zero _ _ _ _ _ hn,point_zero _ _ _ _ _ h,LinearMap.zero_apply,
        map_zero]⟩
  map_add' x y := Subtype.ext (funext fun k => map_add (point j ρ θ f hf k) x y)
  map_smul' c x := Subtype.ext (funext fun k => map_smul (point j ρ θ f hf k) c x)

theorem cosetLift_mul (s : H) (a : L) (x : U) :
    (cosetLift j ρ θ f hf x).val (s.val * j a) = θ s (f (ρ a x)) :=
  point_mul j ρ θ f hf s a x

theorem cosetLift_one (x : U) : (cosetLift j ρ θ f hf x).val 1 = f x := by
  simpa only [OneMemClass.coe_one,map_one,mul_one,Module.End.one_apply] using
    cosetLift_mul j ρ θ f hf 1 1 x

theorem cosetLift_zero {k : J} (hn : ¬ ∃ (s : H) (a : L), k = s.val * j a) (x : U) :
    (cosetLift j ρ θ f hf x).val k = 0 := LinearMap.congr_fun (point_zero j ρ θ f hf hn) x

theorem cosetLift_action (b : L) (x : U) :
    cosetLift j ρ θ f hf (ρ b x) = coind H.subtype θ (j b) (cosetLift j ρ θ f hf x) := by
  refine Subtype.ext (funext fun k => ?_)
  change (cosetLift j ρ θ f hf (ρ b x)).val k = (cosetLift j ρ θ f hf x).val (k * j b)
  by_cases h : ∃ (s : H) (a : L), k = s.val * j a
  · obtain ⟨s,a,rfl⟩ := h
    rw [mul_assoc,← map_mul,cosetLift_mul,cosetLift_mul,map_mul,Module.End.mul_apply]
  · have hn : ¬ ∃ (s : H) (a : L), k * j b = s.val * j a := by
      rintro ⟨s,a,he⟩
      refine h ⟨s,a * b⁻¹,?_⟩
      rw [map_mul,map_inv,← mul_assoc,← he,mul_inv_cancel_right]
    rw [cosetLift_zero _ _ _ _ _ h,cosetLift_zero _ _ _ _ _ hn]

end Langlands.RealReductive.CompactExtension
