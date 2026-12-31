import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalGroups
import Langlands.Endoscopy.Classical.SplitBCIwasawaProof
import Langlands.Representation.RealReductive.InnerType
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Connectedness of the complex symplectic group by transvections -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC ClassicalForm Langlands.RealReductive
open scoped _root_.Matrix

section

variable {n : ℕ}
set_option quotPrecheck false
local notation "V" => (Index .sp n → ℂ)
local notation "G" => ↥(points .sp n ℂ)
local notation "J" => (gram .sp n ℂ)
local notation "B" => (Matrix.toBilin' J)
local notation:max "A" g:arg => (Matrix.toLin' ((g : G).val.val))
local notation "C" => Subgroup.connectedComponentOfOne G

private theorem skew (x y : V) : B x y = - B y x := by
  have hb (u v : V) : B u v = form .sp n ℂ u v := by
    simp only [Matrix.toBilin'_apply, form_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hb, hb]
  simpa [formSign] using form_swap (b := .sp) y x

private theorem alt (x : V) : B x x = 0 := by
  have h := skew x x
  exact (mul_eq_zero.mp (show (2 : ℂ) * B x x = 0 by
    rw [two_mul, ← neg_eq_iff_add_eq_zero, ← h])).resolve_left two_ne_zero

private theorem nonsingular : (B).Nondegenerate := by
  apply LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
  rw [← coe_gramUnit]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (gramUnit .sp n ℂ).isUnit).ne_zero

private theorem act_mul (g h : G) (x : V) : A (g * h) x = A g (A h x) := by
  rw [Subgroup.coe_mul, Units.val_mul, Matrix.toLin'_mul, LinearMap.comp_apply]

private theorem preserve (g : G) (x y : V) : B (A g x) (A g y) = B x y := by
  have h : (g.val.val)ᵀ * J * g.val.val = J := g.property.1
  change (B).comp (A g) (A g) x y = _
  rw [Matrix.toBilin'_comp, h]

/-- The entire transvection line belongs to the identity component. -/
private theorem transvection (v : V) (t : ℂ) :
    ∃ g ∈ C, ∀ x : V, A g x = x + (t * B x v) • v := by
  let f (s : ℂ) : V →ₗ[ℂ] V := LinearMap.id + s • ((B).flip v).smulRight v
  have hf (s : ℂ) (x : V) : f s x = x + (s * B x v) • v := by
    simp [f, mul_smul]
  have hi (s : ℂ) : (f s).toMatrix' * (f (-s)).toMatrix' = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext
    intro x
    simp [hf, alt, neg_smul]
  let u (s : ℂ) : GeneralLinear (size .sp n) ℂ :=
    ⟨(f s).toMatrix', (f (-s)).toMatrix', hi s, by simpa using hi (-s)⟩
  have hu (s : ℂ) : u s ∈ points .sp n ℂ := by
    refine ⟨?_, Subgroup.mem_top _⟩
    change (f s).toMatrix'ᵀ * J * (f s).toMatrix' = J
    apply Matrix.toBilin'.injective
    rw [← Matrix.toBilin'_comp, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change B (f s x) (f s y) = B x y
    simp only [hf, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, alt, skew v y]
    ring
  let a (s : ℂ) : G := ⟨u s, hu s⟩
  have hc : Continuous a := by
    have hM : Continuous fun s : ℂ => (f s).toMatrix' := by
      simp only [f, map_add, map_smul]
      fun_prop
    exact (Units.continuous_iff.mpr ⟨hM, hM.comp continuous_neg⟩ : Continuous u).subtype_mk _
  have h0 : a 0 = 1 := by
    apply Subtype.ext
    apply Units.ext
    change (f 0).toMatrix' = 1
    simp [f]
  refine ⟨a t, (isPreconnected_range hc).subset_connectedComponent ⟨0, h0⟩ ⟨t, rfl⟩, fun x => ?_⟩
  change (f t).toMatrix'.toLin' x = _
  rw [Matrix.toLin'_toMatrix', hf]

private theorem move (x y : V) (h : B x y ≠ 0) :
    ∃ g ∈ C, A g x = y ∧ ∀ z, B z x = B z y → A g z = z := by
  obtain ⟨g, hg, he⟩ := transvection (y - x) (B x y)⁻¹
  refine ⟨g, hg, ?_, fun z hz => ?_⟩
  · simp [he, alt, h]
  · simp [he, hz]

private theorem difference (g : G) (x : V) (hx : A g x ≠ x) :
    ∃ z, B x (A g z - z) ≠ 0 := by
  by_contra! h
  apply hx
  apply sub_eq_zero.mp
  apply nonsingular.1
  intro w
  let z := A (g⁻¹) w
  have hz : A g z = w := by
    dsimp only [z]
    rw [← act_mul, mul_inv_cancel]
    simp
  rw [← hz, map_sub, LinearMap.sub_apply, preserve]
  exact sub_eq_zero.mpr (sub_eq_zero.mp (by simpa only [map_sub] using h z)).symm

/-- A correction in the identity component can fix another vector while
preserving all fixed vectors of the given transformation. -/
private theorem correct (g : G) (x : V) (hx : A g x ≠ x) :
    ∃ c ∈ C, A (c * g) x = x ∧ ∀ w, A g w = w → A (c * g) w = w := by
  have he (w : V) (hw : A g w = w) (v : V) : B w (A g v) = B w v := by
    simpa only [hw] using preserve g w v
  by_cases h : B (A g x) x ≠ 0
  · obtain ⟨c, hc, hc₁, hc₂⟩ := move _ _ h
    refine ⟨c, hc, (act_mul c g x).trans hc₁, fun w hw => ?_⟩
    rw [act_mul, hw, hc₂ w (he w hw x)]
  have hx' : A g (A g x) ≠ A g x := by
    intro h'
    have he' := congrArg (A (g⁻¹)) h'
    rw [← act_mul, ← act_mul, inv_mul_cancel] at he'
    exact hx (by simpa using he')
  obtain ⟨z, hz⟩ := difference g x hx
  obtain ⟨u, hu⟩ := difference g (A g x) hx'
  have hh : ∃ v : V, B x (A g v - v) ≠ 0 ∧ B (A g x) (A g v - v) ≠ 0 := by
    by_cases hz' : B (A g x) (A g z - z) = 0
    · by_cases hu' : B x (A g u - u) = 0
      · refine ⟨z + u, ?_⟩
        rw [map_add, add_sub_add_comm, map_add, map_add, hz', hu', zero_add, add_zero]
        exact ⟨hz, hu⟩
      · exact ⟨u, hu', hu⟩
    · exact ⟨z, hz, hz'⟩
  obtain ⟨v, hv, hv'⟩ := hh
  let y := x + (A g v - v)
  have h₁ : B (A g x) y ≠ 0 := by simpa only [y, map_add, not_ne_iff.mp h, zero_add] using hv'
  have h₂ : B y x ≠ 0 := by
    rw [skew, neg_ne_zero, show y = x + _ from rfl, map_add, alt, zero_add]
    exact hv
  have h₃ (w : V) (hw : A g w = w) : B w y = B w x := by
    simp only [y, map_add, map_sub, he w hw, sub_self, add_zero]
  obtain ⟨a, ha, ha₁, ha₂⟩ := move _ _ h₁
  obtain ⟨b, hb, hb₁, hb₂⟩ := move _ _ h₂
  refine ⟨b * a, (C).mul_mem hb ha, ?_, fun w hw => ?_⟩
  · rw [act_mul, act_mul, ha₁, hb₁]
  · rw [act_mul, hw, act_mul, ha₂ w ((he w hw x).trans (h₃ w hw).symm), hb₂ w (h₃ w hw)]

theorem connectedSpace_sp : ConnectedSpace (points .sp n ℂ) := by
  suffices hall : ∀ g : points .sp n ℂ, g ∈ Subgroup.connectedComponentOfOne (points .sp n ℂ) by
    refine { isPreconnected_univ := ?_, toNonempty := inferInstance }
    rw [← Set.eq_univ_of_forall (show ∀ g : points .sp n ℂ, g ∈ connectedComponent 1 from hall)]
    exact isPreconnected_connectedComponent
  intro g
  let fixed (a : G) := LinearMap.ker (A a - LinearMap.id)
  have mem (a : G) (x : V) : x ∈ fixed a ↔ A a x = x := by
    simp only [fixed, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  let s := Set.range fun k : C => Module.finrank ℂ (fixed (k.val * g))
  have hs : s.Finite := (Set.finite_Iic (Module.finrank ℂ V)).subset (by
    rintro _ ⟨k, rfl⟩
    exact Submodule.finrank_le _)
  obtain ⟨_, ⟨k, rfl⟩, hmax⟩ := s.exists_max_image id hs (Set.range_nonempty _)
  let a := k.val * g
  have hall (x : V) : A a x = x := by
    by_contra hx
    obtain ⟨c, hc, he, hf⟩ := correct a x hx
    have hlt : fixed a < fixed (c * a) := by
      refine lt_of_le_not_ge (fun w hw => (mem _ _).mpr (hf w ((mem _ _).mp hw))) ?_
      exact fun h => hx ((mem _ _).mp (h ((mem _ _).mpr he)))
    apply (Submodule.finrank_lt_finrank_of_lt hlt).not_ge
    apply hmax
    exact ⟨⟨c * k.val, (C).mul_mem hc k.property⟩, by
      exact congrArg (fun m : G => Module.finrank ℂ (fixed m)) (mul_assoc c k.val g)⟩
  have ha : a = 1 := by
    apply Subtype.ext
    apply Units.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    simpa using hall x
  have hg : g = k.val⁻¹ := eq_inv_of_mul_eq_one_right ha
  exact hg ▸ (C).inv_mem k.property

end

theorem sp_isConnectedRealPoints (n : ℕ) : (bcComplex .sp n).IsConnectedRealPoints := by
  have hh : (bcComplex .sp n).hull = points .sp n ℂ := by
    change bcHull .sp n ℂ = bcHull .sp n ℂ ⊓ ⊤
    rw [inf_top_eq]
  refine ⟨(Subgroup.range_subtype _).trans hh.symm, ?_⟩
  have : ConnectedSpace (bcComplex .sp n).hull := hh.symm ▸ connectedSpace_sp (n := n)
  intro p _ h u hu
  exact h ⟨u, hu⟩ (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
