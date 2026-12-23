import Langlands.Endoscopy.Rigid.Global.ResolutionPoints
import Mathlib.Algebra.Category.Grp.Injective

/-! # Lifting compatible geometric points through the resolution

Over an algebraically closed field the isogenies of Kaletha, *Global rigid
inner forms*, §3.5, (3.17), remain surjective on the inverse limit.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Resolution

open Galois

universe u w

variable {F : Type u} [Field F] [NumberField F]
    {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i j : Index F}
    (K : Type w) [Field K] [IsAlgClosed K]

/-- A character on a subgroup extends, by divisibility of `Kˣ`. -/
theorem Points.pull_surjective_algClosed {L L' : Type u} [AddCommGroup L] [AddCommGroup L']
    (f : L →ₗ[ℤ] L') (hf : Function.Injective f) : Function.Surjective (Points.pull K f) := by
  let : DivisibleBy (Additive Kˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn z => by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z.toMul : K) (Nat.pos_of_ne_zero hn)
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact z.toMul.ne_zero (by rw [← hw, zero_pow hn])
    refine ⟨Additive.ofMul (Units.mk0 w hw0), Additive.toMul.injective (Units.ext ?_)⟩
    simpa using hw
  let := AddGroup.divisibleByIntOfDivisibleByNat (Additive Kˣ)
  intro p
  obtain ⟨q, hq⟩ := (Module.Baer.of_divisible (Additive Kˣ)).extension_property_addMonoidHom
    f.toAddMonoidHom hf (MonoidHom.toAdditiveRight (show Multiplicative L →* Kˣ from p))
  exact ⟨AddMonoidHom.toMultiplicativeLeft q, Points.ext fun a =>
    congrArg Additive.toMul (DFunLike.congr_fun hq a)⟩

theorem isogeny_surjective : Function.Surjective (isogeny ι i K) :=
  Points.pull_surjective_algClosed K (X ι i).subtype Subtype.val_injective

theorem transition_surjective_algClosed (h : i ≤ j) :
    Function.Surjective (LevelPoints.transition ι K h) :=
  Points.pull_surjective_algClosed K (inflate ι h).toIntLinearMap (inflate_injective h)

variable {K}

/-- Lift at the larger level while prescribing the image at the smaller one. -/
theorem isogeny_lift_down (h : i ≤ j) (a : TPoints ι i K) (b : UPoints ι j K)
    (hab : downU ι K h b = isogeny ι i K a) :
    ∃ t : TPoints ι j K, isogeny ι j K t = b ∧ downT ι K h t = a := by
  obtain ⟨t, rfl⟩ := isogeny_surjective K b
  rw [downU_isogeny] at hab
  have he : isogeny ι i K (a / downT ι K h t) = 1 := by rw [map_div, hab, div_self']
  obtain ⟨p, hp⟩ := (isogeny_eq_one_iff ι i K _).mp he
  obtain ⟨q, rfl⟩ := transition_surjective_algClosed K h p
  refine ⟨embed ι j K q * t, ?_, ?_⟩
  · rw [map_mul, isogeny_embed, one_mul]
  · rw [map_mul, downT_embed, hp, div_mul_cancel]

variable {S : Tower F} (u : ∀ n, UPoints ι (S.stage n) K)
    (hu : ∀ m n (h : m ≤ n), downU ι K (S.mono h) (u n) = u m)

/-- A compatible lift through every isogeny in a tower. -/
structure IsogenyLift where
  val : ∀ n, TPoints ι (S.stage n) K
  image : ∀ n, isogeny ι (S.stage n) K (val n) = u n
  down : ∀ m n (h : m ≤ n), downT ι K (S.mono h) (val n) = val m

namespace IsogenyLift

private abbrev Fiber (n : ℕ) := {t : TPoints ι (S.stage n) K // isogeny ι (S.stage n) K t = u n}

include hu in
private theorem step (n : ℕ) (a : Fiber u n) :
    ∃ b : Fiber u (n + 1), downT ι K (S.mono (Nat.le_succ n)) b.val = a.val := by
  obtain ⟨t, ht, et⟩ := isogeny_lift_down (S.mono (Nat.le_succ n)) a.val (u (n + 1))
    ((hu _ _ (Nat.le_succ n)).trans a.property.symm)
  exact ⟨⟨t, ht⟩, et⟩

private def lifts : ∀ n, Fiber u n :=
  Nat.rec (motive := Fiber u)
    ⟨(isogeny_surjective K (u 0)).choose, (isogeny_surjective K (u 0)).choose_spec⟩
    (fun n a => (step u hu n a).choose)

/-- Recursive choice starting at the first stage of the tower. -/
def ofCompatible : IsogenyLift u where
  val n := (lifts u hu n).val
  image n := (lifts u hu n).property
  down m n h := by
    induction h with
    | refl => exact downT_self _ _ _ _
    | @step n h ih =>
      have e : downT ι K (S.mono (Nat.le_succ n)) (lifts u hu (n + 1)).val =
          (lifts u hu n).val := (step u hu n (lifts u hu n)).choose_spec
      rw [← downT_trans ι K (S.mono h) (S.mono (Nat.le_succ n)) _, e, ih]

end IsogenyLift

end Langlands.Endoscopy.Rigid.Global.Resolution
