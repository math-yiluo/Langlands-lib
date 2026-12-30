import Langlands.Stabilization.Geometric.UnipotentRadicalProduct
import Langlands.GroupScheme.Rational.UnipotentProductBound

/-! # Unipotence along a translate of the unipotent radical -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

/-- Each block of `d` differences for `x * j y` contributes at least one
radical difference, where `d` kills the difference for `x`. -/
private theorem nilpotent_mul_of_normal {H N A : Type*} [Group H] [Group N] [Ring A]
    (f : H →* A) (j : N →* H) (x : H) (y : N) (m : ℕ)
    (hn : ∀ z : H, ∃ w : N, j y * z = z * j w)
    (hu : ∀ l : List N, m ≤ l.length → (l.map (fun w => f (j w) - 1)).prod = 0)
    (hx : IsNilpotent (f x - 1)) : IsNilpotent (f (x * j y) - 1) := by
  obtain ⟨d, hd⟩ := hx
  let D := f (x * j y) - 1
  let X := f x - 1
  let P (l : List N) := (l.map (fun w => f (j w) - 1)).prod
  have step (n : ℕ) (l : List N) (hl : m ≤ n + l.length) (z : H) :
      D ^ (n * d) * (f z * P l) = 0 := by
    induction n generalizing l z with
    | zero => rw [show P l = 0 from hu l (by omega), mul_zero, mul_zero]
    | succ n ih =>
      let B := D ^ (n * d)
      have aux (k : ℕ) (a : H) : D ^ k * (B * (f a * P l)) = B * (X ^ k * (f a * P l)) := by
        induction k generalizing a with
        | zero => simp
        | succ k ihk =>
          obtain ⟨w, hw⟩ := hn a
          have hz : B * (f (x * a) * P (w :: l)) = 0 :=
            ih (w :: l) (by rw [List.length_cons]; omega) (x * a)
          have split : D * (f a * P l) =
              f (x * a) * P (w :: l) + (f (x * a) * P l - f a * P l) := by
            have hw' : f (x * j y) * f a = f (x * a) * f (j w) := by
              rw [← map_mul, ← map_mul, mul_assoc, hw, mul_assoc]
            change (f (x * j y) - 1) * _ = f (x * a) * ((f (j w) - 1) * P l) + _
            rw [sub_mul, one_mul, ← mul_assoc, hw', sub_mul, one_mul, mul_sub, ← mul_assoc]
            abel
          have rest : X * (f a * P l) = f (x * a) * P l - f a * P l := by
            rw [show X = f x - 1 from rfl, sub_mul, one_mul, ← mul_assoc, map_mul]
          have cb : D * B = B * D := (Commute.self_pow D _).eq
          rw [pow_succ, mul_assoc, ← mul_assoc D B, cb, mul_assoc B D, split, mul_add B, hz,
            zero_add, mul_sub B, mul_sub, ihk, ihk, ← mul_sub, ← mul_sub, ← rest,
            ← mul_assoc (X ^ k), ← pow_succ]
      rw [Nat.succ_mul, add_comm, pow_add, mul_assoc, aux d z,
        show X ^ d = 0 from hd, zero_mul, mul_zero]
  refine ⟨m * d, ?_⟩
  simpa only [P, List.map_nil, List.prod_nil, map_one, one_mul, mul_one] using
    step m [] (by simp) 1

private theorem rational_product_bound {F : Type u} [Field F]
    {U : GroupScheme (Spec (CommRingCat.of F))} (hu : IsUnipotent U)
    (m : ℕ) (ρ : MatrixRepresentation U (Fin m)) (l : List (rationalPoints U))
    (hl : m ≤ l.length) : (l.map (fun w => (ρ.rationalMatrix w).val - 1)).prod = 0 := by
  let R := CommRingCat.of F
  let T := Over.mk (𝟙 (Spec R))
  have h := MatrixRepresentation.hasUnipotentProductBound_of_isUnipotent hu m ρ T l hl
  have he := congrArg (Scheme.ΓSpecIso R).hom.hom.mapMatrix h
  simp only [map_list_prod, List.map_map, Function.comp_def, map_sub, map_one, map_zero] at he
  exact he

theorem unipotentRadicalProduct : UnipotentRadicalProductStatement.{u} := by
  intro F _ _ C D P U l r p hu hn x hx y m ρ
  let f := (Units.coeHom _).comp (ρ.restrict p).rationalMatrix
  let j := rationalPoints.map r
  let a := rationalPoints.map l x
  have hn' (z : rationalPoints P) : ∃ w, j y * z = z * j w := by
    have h := hn _ z⁻¹ (j y) (Subgroup.mem_top _) ⟨y, rfl⟩
    change ∃ w, j w = z⁻¹ * j y * (z⁻¹)⁻¹ at h
    obtain ⟨w, hw⟩ := h
    exact ⟨w, by rw [hw, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]⟩
  have hr (z : rationalPoints U) : f (j z) = ((ρ.restrict p).restrict r |>.rationalMatrix z).val := by
    rw [MatrixRepresentation.rationalMatrix_restrict]
    rfl
  have hprod (s : List (rationalPoints U)) (hs : m ≤ s.length) :
      (s.map (fun z => f (j z) - 1)).prod = 0 := by
    simp_rw [hr]
    exact rational_product_bound hu m _ s hs
  have ha : IsNilpotent (f a - 1) := by
    have h := hx m ((ρ.restrict p).restrict l)
    rw [MatrixRepresentation.rationalMatrix_restrict] at h
    exact h
  have h := nilpotent_mul_of_normal f j a y m hn' hprod ha
  change IsNilpotent (((ρ.restrict p).rationalMatrix (a * j y)).val - 1) at h
  rw [MatrixRepresentation.rationalMatrix_restrict, MonObj.mul_comp] at h
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]
  exact h

end Langlands.Stabilization.Geometric
