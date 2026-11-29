import Langlands.Covering.KazhdanPatterson.AdelicSteinbergSplitting
import Langlands.Covering.KazhdanPatterson.PullbackSplittings

/-! # Agreement of integral sections and canonical root lifts -/

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open GroupExtensionPushout (Section)
open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL transvection transvection_add)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

section Transvection

variable {F : Type*} [Field F] {m : ℕ} (O : Subring F) {i j : Fin m} (hij : i ≠ j)

/-- A root element with integral parameter belongs to the integral special linear subgroup. -/
theorem transvection_mem_integralSpecialLinear (a : F) (ha : a ∈ O) :
    transvection hij a ∈ integralSpecialLinear m O := by
  have him (b : F) (hb : b ∈ O) (k l : Fin m) : toGL (transvection hij b) k l ∈ O := by
    change Matrix.transvection i j b k l ∈ O
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    exact O.add_mem (ite_mem.mpr ⟨fun _ => O.one_mem, fun _ => O.zero_mem⟩)
      (ite_mem.mpr ⟨fun _ => hb, fun _ => O.zero_mem⟩)
  change toGL (transvection hij a) ∈ GeneralLinearGroup.integralSubgroup (Fin m) O
  refine (GeneralLinearGroup.mem_integralSubgroup (Fin m) O _).2 ⟨him a ha, fun k l => ?_⟩
  rw [← map_inv, Matrix.SpecialLinearGroup.transvection_inv]
  exact him (-a) (O.neg_mem ha) k l

/-- The integral transvection homomorphism with its parameter in the coefficient subring. -/
def integralTransvectionHom : Multiplicative O →* integralSpecialLinear m O where
  toFun a := ⟨transvection hij a.toAdd, transvection_mem_integralSpecialLinear O hij _ a.toAdd.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (transvection_add hij _ _)

variable {W : Type*} [Group W] (q : W →* SpecialLinearGroup (Fin m) F) (e : ℕ)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)
  (s : integralSpecialLinear m O →* W) (hs : ∀ u, q (s u) = u.val)
  (u : Multiplicative F →* W) (hu : ∀ t : F, q (u (Multiplicative.ofAdd t)) = transvection hij t)

include hc hk hs hu in
/-- If the covering exponent is invertible in the subring, the section on integral points
agrees with the lifted root homomorphism on all integral parameters. -/
theorem integralTransvectionSplitting_eq (he : (e : F) ≠ 0) (hei : (e : F)⁻¹ ∈ O) (a : O) :
    s (integralTransvectionHom O hij (Multiplicative.ofAdd a)) = u (Multiplicative.ofAdd (a : F)) := by
  let b : O := ⟨(e : F)⁻¹ * a, O.mul_mem hei a.property⟩
  have hb : e • b = a := by
    apply Subtype.ext
    change e • ((e : F)⁻¹ * (a : F)) = (a : F)
    rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ he, one_mul]
  let t := integralTransvectionHom O hij
  have hp : q (s (t (Multiplicative.ofAdd b))) = q (u (Multiplicative.ofAdd (b : F))) := by
    rw [hs, hu]
    rfl
  calc
    s (t (Multiplicative.ofAdd a)) = (s (t (Multiplicative.ofAdd b))) ^ e := by
      rw [← map_pow, ← map_pow]
      exact congrArg (fun x : O => s (t (Multiplicative.ofAdd x))) hb.symm
    _ = (u (Multiplicative.ofAdd (b : F))) ^ e := pow_eq_of_map_eq_of_central_kernel e q hc hk hp
    _ = u (Multiplicative.ofAdd (a : F)) := by
      rw [← map_pow]
      exact congrArg (fun x : O => u (Multiplicative.ofAdd (x : F))) hb

end Transvection

section Steinberg

universe u

variable {F E A : Type u} [Field F] [Field E] [CommGroup A] {r e : ℕ} (f : F →+* E)
  (hc : (typeASteinbergProjection r E).ker ≤ Subgroup.center (TypeASteinbergGroup r E))
  (ρ : (typeASteinbergProjection r E).ker →* A) (O : Subring E)

variable (s : integralSpecialLinear (r + 1) O →*
    (steinbergPushoutCocycle (r := r) (F := E) (A := A) hc ρ).Extension)
  (hs : ∀ u, (s u).right = u.val)

include hs in
/-- An integral rational root generator has coefficient one in the local coordinates adapted
to the integral special-linear splitting. -/
theorem steinbergFieldPushoutLevelMap_root_left (hA : ∀ a : A, a ^ e = 1)
    (he : (e : E) ≠ 0) (hei : (e : E)⁻¹ ∈ O) (α : TypeARoot (r + 1)) (t : F) (ht : f t ∈ O) :
    (steinbergFieldPushoutLevelMap f hc ρ s
      (SteinbergGroup.rootGenerator (typeASteinbergData r) α t)).left = 1 := by
  let σ := steinbergPushoutCocycle (r := r) (F := E) (A := A) hc ρ
  let sectionSL := Section.ofSurjective (q := typeASteinbergProjection r E)
    (typeASteinbergProjection_surjective r E)
  let φ : TypeASteinbergGroup r E →* σ.Extension := sectionSL.centralPushoutHom ρ hc
  let u := φ.comp (typeASteinbergRootHom (F := E) α)
  have hu (x : E) : projection σ (u (Multiplicative.ofAdd x)) = transvection α.property x := by
    change typeASteinbergProjection r E (SteinbergGroup.rootGenerator (typeASteinbergData r) α x) = _
    exact typeASteinbergProjection_rootGenerator α x
  let a : O := ⟨f t, ht⟩
  let x := integralTransvectionHom O α.property (Multiplicative.ofAdd a)
  have hroot : s x = u (Multiplicative.ofAdd (f t)) :=
    integralTransvectionSplitting_eq O α.property (projection σ) e σ.ker_projection_le_center
      (σ.ker_projection_pow e hA) s hs u hu he hei a
  have hmap : steinbergFieldPushoutMap f hc ρ
      (SteinbergGroup.rootGenerator (typeASteinbergData r) α t) = u (Multiplicative.ofAdd (f t)) := by
    change φ (SteinbergGroup.fieldMap (typeASteinbergData r) f
      (SteinbergGroup.rootGenerator (typeASteinbergData r) α t)) =
      φ (SteinbergGroup.rootGenerator (typeASteinbergData r) α (f t))
    rw [SteinbergGroup.fieldMap_rootGenerator]
  let equiv := CentralTwoCocycle.levelNormalizationEquiv σ s
  change (equiv.symm (steinbergFieldPushoutMap f hc ρ
    (SteinbergGroup.rootGenerator (typeASteinbergData r) α t))).left = 1
  rw [hmap, ← hroot, ← CentralTwoCocycle.levelNormalizationEquiv_sectionMap σ s hs x]
  change (equiv.symm (equiv _)).left = 1
  rw [MulEquiv.symm_apply_apply]
  rfl

end Steinberg

end Langlands.KazhdanPatterson
