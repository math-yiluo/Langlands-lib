import Langlands.Stabilization.Global.HeckeCentralPower
import Langlands.Endoscopy.Classical.EvenOrthogonalComponentProof
import Langlands.Endoscopy.Classical.EvenOrthogonalRationalPoints
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof
import Mathlib.LinearAlgebra.Reflection

/-! # The fixed split centre for the even orthogonal triplet -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre
open Langlands.Endoscopy.EvenOrthogonal

namespace Langlands.Stabilization.Global.HeckeOrthogonalPower

section Orthogonal

variable {F : Type} [Field F] [CharZero F] {m : ℕ} {d : Fˣ}
local notation "B" => form m d

omit [CharZero F] in
private theorem symmetric (x y : Space m F) : (B) x y = (B) y x := by
  have h := (B).conj_swap y x
  change (B) x y = ((↑(1 : ℤˣ) : ℤ) : F) * (B) y x at h
  simpa using h

/-- Commutation with the reflection in the line of a nonisotropic vector
forces an isometry to act on that line by a scalar of square one. -/
private theorem sq_apply (g : full m d) (hg : g ∈ Subgroup.center (full m d))
    (v : Space m F) (hv : (B) v v ≠ 0) : g.val (g.val v) = v := by
  let f : Module.Dual F (Space m F) :=
    { toFun := fun x => (2 / (B) v v) * (B) x v
      map_add' := fun x y => by rw [(B).map_add_left, mul_add]
      map_smul' := fun a x => by
        change 2 / (B) v v * (B) (a • x) v = a * (2 / (B) v v * (B) x v)
        rw [(B).map_smul_left, mul_left_comm] }
  have hf : f v = 2 := div_mul_cancel₀ _ hv
  have hr : Module.reflection hf ∈ full m d := by
    intro x y
    rw [Module.reflection_apply, Module.reflection_apply, (B).map_sub_left,
      (B).map_sub_right, (B).map_sub_right, (B).map_smul_left, (B).map_smul_right,
      (B).map_smul_left, (B).map_smul_right, symmetric v y]
    change (B) x y - (B) x v * (2 / (B) v v * (B) y v) -
      (2 / (B) v v * (B) x v * (B) y v -
        2 / (B) v v * (B) x v * ((B) v v * (2 / (B) v v * (B) y v))) = (B) x y
    field_simp
    ring
  have he := congrArg (fun a : full m d => a.val v)
    (Subgroup.mem_center_iff.mp hg ⟨_, hr⟩)
  change Module.reflection hf (g.val v) = g.val (Module.reflection hf v) at he
  rw [Module.reflection_apply_self, map_neg, Module.reflection_apply] at he
  have htwo : f (g.val v) • v = (2 : F) • g.val v := by
    rw [two_smul]
    exact (sub_sub_cancel (g.val v) (f (g.val v) • v)).symm.trans
      (by rw [he, sub_neg_eq_add])
  let c := (2 : F)⁻¹ * f (g.val v)
  have hc : g.val v = c • v := by
    unfold c
    rw [mul_smul, htwo, inv_smul_smul₀ two_ne_zero]
  have hu : c * c = 1 := by
    apply mul_right_cancel₀ hv
    have hi := (B).isometryGroup_apply g v v
    rw [hc, (B).map_smul_left, (B).map_smul_right] at hi
    change c * ((B) v v * c) = (B) v v at hi
    rw [one_mul, mul_assoc, mul_comm c ((B) v v), hi]
  rw [hc, map_smul, hc, ← mul_smul, hu, one_smul]

theorem central_sq (g : full m d) (hg : g ∈ Subgroup.center (full m d)) : g ^ 2 = 1 := by
  rw [sq]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change g.val (g.val v) = v
  by_cases hv : (B) v v = 0
  · let w : Space m F := Pi.single (.inl none) 1
    have hw : (B) w w ≠ 0 := by
      change pairing m d w w ≠ 0
      simp [w, pairing]
    by_cases hp : (B) (v + w) (v + w) = 0
    · have hm : (B) (v - w) (v - w) ≠ 0 := by
        intro hn
        simp only [(B).map_add_left, (B).map_add_right] at hp
        simp only [(B).map_sub_left, (B).map_sub_right] at hn
        apply hw
        linear_combination hp / 2 + hn / 2 - hv
      have he := sq_apply g hg (v - w) hm
      rwa [map_sub, map_sub, sq_apply g hg w hw, sub_left_inj] at he
    · have he := sq_apply g hg (v + w) hp
      rwa [map_add, map_add, sq_apply g hg w hw, add_left_inj] at he
  · exact sq_apply g hg v hv

/-- Multiplying with the reflection conjugate gives an element central
in both determinant components of the full group. -/
theorem norm_sq (z : special m d) (hz : z ∈ Subgroup.center (special m d)) :
    (action m d (-1) z * z) ^ 2 = 1 := by
  let α := action m d (-1)
  let w := α z * z
  have ha (a : special m d) : α (α a) = a := by
    change (action m d (-1) * action m d (-1)) a = a
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
    rfl
  have hw : w ∈ Subgroup.center (special m d) := by
    refine (Subgroup.center _).mul_mem (Subgroup.mem_center_iff.mpr ?_) hz
    intro x
    obtain ⟨a, rfl⟩ := α.surjective x
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz a]
  have hs (a : special m d) : a.val * w.val = w.val * a.val :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hw a)
  have he : epsilon m d * w.val = w.val * epsilon m d := by
    have hu : α w = w := by
      unfold w
      rw [map_mul, ha, Subgroup.mem_center_iff.mp hz (α z)]
    exact mul_inv_eq_iff_eq_mul.mp ((action_neg_one w).symm.trans (congrArg Subtype.val hu))
  apply Subtype.ext
  apply central_sq w.val
  apply Subgroup.mem_center_iff.mpr
  intro x
  by_cases hx : x ∈ special m d
  · exact hs ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := (det_neg_one_iff x).mp ((notMem_special_iff x).mp hx)
  rw [mul_assoc, he, ← mul_assoc, hs, mul_assoc]

open MatrixModel

/-- The concrete orthogonal coordinates on rational points. -/
def coordinates (m : ℕ) (d : Fˣ) : rationalPoints (scheme m d) ≃* special m d := by
  letI : TopologicalSpace F := ⊥
  letI : DiscreteTopology F := ⟨rfl⟩
  exact (MatrixModel.equiv m d).toMulEquiv.trans (Comparison.specialEquiv m d).symm

end Orthogonal

open MatrixModel HeckeCentralPower Langlands.Stabilization.Spectral
open Langlands.TraceFormula.AdelicGroupAutomorphism

variable {F : Type} [Field F] [NumberField F] (m : ℕ) (d : Fˣ)
local notation "G" => scheme m d

/-- The nonidentity component can be represented by any rational
isometry of determinant minus one. -/
def Represents (θ : (G) ≅ (G)) (r : full m d) : Prop :=
  (det m d r).val = -1 ∧ ∀ x, (coordinates m d (rationalPoints.map θ.hom x)).val =
    r * (coordinates m d x).val * r⁻¹

variable [LocallyOfFiniteType (scheme m d).X.hom]

theorem killed (θ : (G) ≅ (G)) (r : full m d) (hr : Represents m d θ r) :
    Killed θ 2 := by
  intro a
  let z := rationalPoints.map (canonicalComponent F (G)) a
  let e := coordinates m d
  have hz : z ∈ Subgroup.center (rationalPoints (G)) :=
    (isSplitComponent_canonicalComponent F (G)).1.range_le_center ⟨a, rfl⟩
  have hc : e z ∈ Subgroup.center (special m d) := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz y]
  have he : e (rationalPoints.map θ.hom z) = action m d (-1) (e z) := by
    apply Subtype.ext
    obtain ⟨b, hb⟩ := (det_neg_one_iff r).mp ((matrix_det r).trans hr.1)
    have ha : b * action m d (-1) (e z) = action m d (-1) (e z) * b := by
      let α := action m d (-1)
      obtain ⟨y, hy⟩ := α.surjective b
      rw [← hy]
      change α y * α (e z) = α (e z) * α y
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hc y]
    have hb' : b.val * (action m d (-1) (e z)).val =
        (action m d (-1) (e z)).val * b.val := congrArg Subtype.val ha
    refine (hr.2 z).trans ?_
    change r * (e z).val * r⁻¹ = _
    rw [hb, mul_inv_rev, mul_assoc b.val (epsilon m d), ← mul_assoc _ _ b.val⁻¹,
      mul_assoc b.val _ (epsilon m d)⁻¹,
      ← action_neg_one, hb', mul_inv_cancel_right]
  apply e.injective
  change e ((rationalPoints.map θ.hom z * z) ^ 2) = e 1
  rw [map_pow, map_mul, he, norm_sq _ hc, map_one]

variable [IsAffineHom (scheme m d).X.hom] {T : AdelicTwist F (scheme m d)}

theorem comparison (D : HeckeData F (G)) (M : AdelicDiscreteModel T)
    (ht : ∀ x, D.θ x = adelicAut F T.theta x)
    (r : full m d) (hr : Represents m d T.theta.asIso r) : Conclusion D M :=
  HeckeCentralPower.comparison D M ht ⟨2, by decide, killed m d T.theta.asIso r hr⟩

end Langlands.Stabilization.Global.HeckeOrthogonalPower

namespace Langlands.Stabilization.Global
open MatrixModel Spectral HeckeOrthogonalPower

/-- Central normalization for the even orthogonal triplet, including the
rank-one case. -/
def HeckeOrthogonalPowerStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (m : ℕ) (d : Fˣ)
    [LocallyOfFiniteType (scheme m d).X.hom] [IsAffineHom (scheme m d).X.hom]
    {T : AdelicTwist F (scheme m d)} (D : HeckeData F (scheme m d))
    (M : AdelicDiscreteModel T),
    (∀ x, D.θ x = Langlands.TraceFormula.AdelicGroupAutomorphism.adelicAut F T.theta x) →
    ∀ r : full m d, Represents m d T.theta.asIso r →
    HeckeCentralPower.Killed T.theta.asIso 2 ∧ HeckeCentralPower.Conclusion D M

end Langlands.Stabilization.Global
