import Langlands.Endoscopy.Cover.QuadraticWeilTopology

/-! # Change of lift in the quadratic relative Weil extension -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2
open NormalizedTwoCocycle.Extension
open scoped Classical QuadraticAlgebra
attribute [local instance] quadraticSmul quadraticAction

section Algebra

variable {F : Type} [Field F] {d : F} {u v : Fˣ} {x y : (Extension d)ˣ}
local notation "N" => Units.map (Algebra.norm F (S := Extension d))

private theorem scalar_norm (a : (Extension d)ˣ) : scalarUnits d (N a) = a * star a := by
  apply Units.ext
  change algebraMap F (Extension d) (Algebra.norm F a.val) = a.val * star a.val
  rw [norm_eq, QuadraticAlgebra.algebraMap_norm_eq_mul_star]

private theorem norm_ratio_iff : N x = u / v ↔ x * star x * scalarUnits d v = scalarUnits d u := by
  have hi : Function.Injective (scalarUnits d) := by
    intro a b h
    apply Units.ext
    exact (algebraMap F (Extension d)).injective (congrArg Units.val h)
  rw [eq_div_iff_mul_eq', ← hi.eq_iff, map_mul, scalar_norm]

private theorem product_left (w z : Relative d u) : (w * z).left =
    w.left * (if w.right = 1 then z.left else star z.left) *
      (if w.right = 1 ∨ z.right = 1 then 1 else scalarUnits d u) := rfl

/-- Change the square of the distinguished lift from `u` to `v`, sending the
old lift to `x` times the new lift and fixing the quadratic field units. -/
def changeFlip (hx : N x = u / v) : Relative d u ≃* Relative d v where
  toFun w := ⟨w.left * (if w.right = 1 then 1 else x), w.right⟩
  invFun w := ⟨w.left / (if w.right = 1 then 1 else x), w.right⟩
  left_inv w := NormalizedTwoCocycle.Extension.ext (mul_div_cancel_right _ _) rfl
  right_inv w := NormalizedTwoCocycle.Extension.ext (div_mul_cancel _ _) rfl
  map_mul' w z := by
    refine NormalizedTwoCocycle.Extension.ext ?_ rfl
    dsimp only
    rw [product_left, product_left, mul_right]
    rcases Int.units_eq_one_or w.right with hw | hw <;>
      rcases Int.units_eq_one_or z.right with hz | hz <;>
      simp [hw, hz, star_mul', ← norm_ratio_iff.mp hx] <;> ac_rfl

variable (hx : Units.map (Algebra.norm F (S := Extension d)) x = u / v)

theorem changeFlip_left (w : Relative d u) :
    (changeFlip hx w).left = w.left * (if w.right = 1 then 1 else x) := rfl

theorem changeFlip_right (w : Relative d u) : (changeFlip hx w).right = w.right := rfl

theorem changeFlip_unit (a : (Extension d)ˣ) :
    changeFlip hx (unitLift d u a) = unitLift d v a := by
  refine NormalizedTwoCocycle.Extension.ext ?_ rfl
  simp [changeFlip_left, unitLift]

theorem changeFlip_flip : changeFlip hx (flipLift d u) = unitLift d v x * flipLift d v := by
  apply NormalizedTwoCocycle.Extension.ext
  · rw [changeFlip_left, product_left]
    simp [flipLift, unitLift]
  · simp [changeFlip_right, flipLift, unitLift]

/-- Every map of extensions is one of the displayed isomorphisms. -/
theorem exists_changeFlip (e : Relative d u →* Relative d v)
    (hk : ∀ a, e (unitLift d u a) = unitLift d v a)
    (hp : ∀ w, (e w).right = w.right) :
    ∃ a : (Extension d)ˣ, ∃ ha : N a = u / v, ∀ w, e w = changeFlip ha w := by
  let a := (e (flipLift d u)).left
  have he : (e (flipLift d u)).right = -1 := hp _
  have hsq : flipLift d u * flipLift d u = unitLift d u (scalarUnits d u) := by
    apply NormalizedTwoCocycle.Extension.ext
    · rw [product_left]
      simp [flipLift, unitLift]
    · simp [flipLift, unitLift]
  have ha : N a = u / v := by
    have h := congrArg e hsq
    rw [map_mul, hk] at h
    have h' := congrArg NormalizedTwoCocycle.Extension.left h
    rw [product_left, he] at h'
    exact norm_ratio_iff.mpr (by simpa [a, unitLift] using h')
  refine ⟨a, ha, fun w => ?_⟩
  have h : e (flipLift d u) = changeFlip ha (flipLift d u) := by
    refine NormalizedTwoCocycle.Extension.ext ?_ he
    rw [changeFlip_left]
    simp [a, flipLift]
  rw [← inl_mul_sectionMap (quadraticClass d u) w, map_mul, map_mul]
  change e (unitLift d u w.left) * _ = changeFlip ha (unitLift d u w.left) * _
  rw [hk, changeFlip_unit]
  rcases Int.units_eq_one_or w.right with hw | hw
  · rw [hw, show sectionMap (quadraticClass d u) 1 = 1 from rfl, map_one, map_one]
  · rw [hw]
    exact congrArg (_ * ·) h

/-- Local non-norm representatives always admit a change of lift. -/
theorem exists_norm_ratio [Fact (¬ IsSquare d)] (hl : LocalClasses d)
    (hu : u ∉ normSubgroup d) (hv : v ∉ normSubgroup d) :
    ∃ a : (Extension d)ˣ, N a = u / v := by
  obtain ⟨e, -⟩ := hl.1
  have hn (b : Fˣ) (hb : b ∉ normSubgroup d) : e (QuotientGroup.mk b) = -1 := by
    refine (Int.units_eq_one_or _).resolve_left fun h => hb ?_
    exact (QuotientGroup.eq_one_iff _).mp (e.injective (h.trans (map_one e).symm))
  exact (show u / v ∈ normSubgroup d from
    QuotientGroup.eq_iff_div_mem.mp (e.injective ((hn u hu).trans (hn v hv).symm)))

/-- A different witness for the same norm ratio acts by kernel conjugation. -/
theorem changeFlip_inner [CharZero F] [Fact (¬ IsSquare d)] (hy : N y = u / v) :
    ∃ a : (Extension d)ˣ, ∀ w, changeFlip hx w =
      unitLift d v a * changeFlip hy w * (unitLift d v a)⁻¹ := by
  have hxy : x / y ∈ Torus d := by rw [MonoidHom.mem_ker, map_div, hx, hy, div_self']
  obtain ⟨a, ha⟩ := hilbertMap_surjective (⟨x / y, hxy⟩ : Torus d)
  have he : a / star a = x / y := congrArg Subtype.val ha
  rw [div_eq_div_iff_mul_eq_mul] at he
  refine ⟨a, fun w => ?_⟩
  symm
  rw [mul_inv_eq_iff_eq_mul]
  apply NormalizedTwoCocycle.Extension.ext
  · rw [product_left, product_left, changeFlip_left, changeFlip_left, changeFlip_right,
      changeFlip_right]
    by_cases hw : w.right = 1
    · simp [hw, unitLift, mul_comm]
    · simp [hw, unitLift]
      rw [mul_left_comm a, mul_assoc w.left, he, ← mul_assoc]
  · simp [changeFlip_right, unitLift]

end Algebra

section Topology

attribute [local instance] extensionTopology extension_ring relative_topologicalGroup

variable {F : Type} [NontriviallyNormedField F] {d : F} {u v : Fˣ} {x : (Extension d)ˣ}
  (hx : Units.map (Algebra.norm F (S := Extension d)) x = u / v)

/-- The change of lift with the product topologies. -/
def changeFlipHomeo : Relative d u ≃ₜ* Relative d v where
  toMulEquiv := changeFlip hx
  continuous_toFun := by
    have h : Continuous (fun i : ℤˣ => if i = 1 then (1 : (Extension d)ˣ) else x) :=
      continuous_of_discreteTopology
    exact (homeomorphProd (quadraticClass d v)).symm.continuous.comp
      (((continuous_left _).mul (h.comp (continuous_right _))).prodMk (continuous_right _))
  continuous_invFun := by
    have h : Continuous (fun i : ℤˣ => if i = 1 then (1 : (Extension d)ˣ) else x) :=
      continuous_of_discreteTopology
    exact (homeomorphProd (quadraticClass d u)).symm.continuous.comp
      (((continuous_left _).div' (h.comp (continuous_right _))).prodMk (continuous_right _))

end Topology

end Langlands.Endoscopy.Cover.EndoscopicSL2
