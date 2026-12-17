import Langlands.Ngo.CameralEvaluation
import Langlands.Ngo.ToralWeylFreeProof

/-! # A regular lift detects equivariant points -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct
universe u v z

namespace Langlands.Ngo.Cameral

section Independence

variable {R B T W : Type*} [CommRing R] [CommRing B] [Algebra R B] [CommRing T] [Group W]
  (ρ : W →* (B →ₐ[R] B)) (i : B →+* T) (d : R)

/-- In a linear relation between translates, the identity coefficient vanishes
when the differences for each nonidentity element generate the unit ideal after
mapping to the coefficient ring. -/
private theorem coefficient_zero (hu : IsUnit (i (algebraMap R B d)))
    (hd : ∀ w : W, w ≠ 1 → algebraMap R B d ∈ Ideal.span (Set.range fun a => ρ w a - a))
    (s : Finset W) (h1 : 1 ∈ s) (c : W → T)
    (h : ∀ a, ∑ w ∈ s, c w * i (ρ w a) = 0) : c 1 = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases hs : ∀ w ∈ s, w = 1
    · have he : s = {1} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, hs⟩
      simpa [he] using h 1
    push Not at hs
    obtain ⟨w, hw, hw1⟩ := hs
    suffices c 1 * i (algebraMap R B d) = 0 by
      exact (hu.mul_left_inj).mp (this.trans (zero_mul _).symm)
    have hdw := hd w hw1
    generalize algebraMap R B d = r at hdw ⊢
    induction hdw using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨b, rfl⟩ := ht
      let e (v : W) := c v * (i (ρ w b) - i (ρ v b))
      have he : ∀ a, ∑ v ∈ s.erase w, e v * i (ρ v a) = 0 := by
        intro a
        have hz : e w * i (ρ w a) = 0 := by simp [e]
        rw [← add_zero (∑ v ∈ s.erase w, _), ← hz, Finset.sum_erase_add _ _ hw, hz]
        calc
          _ = (∑ v ∈ s, c v * i (ρ v a)) * i (ρ w b) - ∑ v ∈ s, c v * i (ρ v (b * a)) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [e, map_mul]
            ring
          _ = 0 := by rw [h, h, zero_mul, sub_zero]
      have he1 := ih _ (Finset.erase_ssubset hw) (Finset.mem_erase.mpr ⟨hw1.symm, h1⟩) e he
      simpa [e] using he1
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, mul_add, ha, hb, add_zero]
    | smul a t _ ht => rw [smul_eq_mul, map_mul, mul_left_comm, ht, mul_zero]

end Independence

section Trace

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  {D : Type v} [Group D] [Fintype D] (ρ : D →* (B →ₐ[R] B))
  (A : CommAlgCat.{u} (CommRingCat.of R))

private theorem trace_in_base (hρ : ∀ b, (∀ g, ρ g b = b) → ∃ r, algebraMap R B r = b)
    (z : B ⊗[R] A) : ∃ a : A, ∑ w, FixedWeil.act ρ A w z = (1 : B) ⊗ₜ[R] a := by
  induction z using TensorProduct.inductionOn with
  | tmul b a =>
    obtain ⟨r, hr⟩ := hρ (∑ w, ρ w b) (by
      intro g
      rw [map_sum]
      exact (show ∑ w, ρ g (ρ w b) = ∑ w, ρ (g * w) b from
        Finset.sum_congr rfl fun w _ => by rw [map_mul]; rfl).trans
        (Equiv.sum_comp (Equiv.mulLeft g) (fun w => ρ w b)))
    refine ⟨r • a, ?_⟩
    change (∑ w, ρ w b ⊗ₜ[R] a) = _
    rw [← TensorProduct.sum_tmul, ← hr, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp only [map_add, Finset.sum_add_distrib, ha, hb, TensorProduct.tmul_add]⟩

private theorem eval_translates_zero (hρ : ∀ b, (∀ g, ρ g b = b) → ∃ r, algebraMap R B r = b)
    (d : R) (hu : IsUnit (algebraMap R A d))
    (hd : ∀ w : D, w ≠ 1 → algebraMap R B d ∈ Ideal.span (Set.range fun a => ρ w a - a))
    (ev : B ⊗[R] A →ₐ[R] A) (hev : ∀ a : A, ev (1 ⊗ₜ[R] a) = a)
    (z : B ⊗[R] A) (hz : ∀ w, ev (FixedWeil.act ρ A w z) = 0) : z = 0 := by
  let i : B →ₐ[R] B ⊗[R] A := Algebra.TensorProduct.includeLeft
  let j : A →ₐ[R] B ⊗[R] A := Algebra.TensorProduct.includeRight
  have hui : IsUnit (i.toRingHom (algebraMap R B d)) := by
    change IsUnit (i _)
    rw [i.commutes, ← j.commutes]
    exact hu.map j
  let c := fun w => FixedWeil.act ρ A w z
  have hc : c 1 = z := by
    simp only [c, FixedWeil.act, map_one]
    exact congrArg (fun f : B ⊗[R] A →ₐ[R] B ⊗[R] A => f z) Algebra.TensorProduct.map_id
  rw [← hc]
  apply coefficient_zero ρ i.toRingHom d hui hd Finset.univ (Finset.mem_univ _) c
  intro a
  obtain ⟨u, he⟩ := trace_in_base ρ A hρ (z * i a)
  have hu' : u = 0 := by
    rw [← hev u, ← he, map_sum]
    exact Finset.sum_eq_zero fun w _ => by rw [map_mul, map_mul, hz, zero_mul]
  rw [hu', TensorProduct.tmul_zero] at he
  refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) he
  rw [map_mul]
  rfl

end Trace

variable {k : Type u} [Field k] {I : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y} [Finite I]
  [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y] [P.IsReduced]
  {b : P.Base} {A : Type u} [CommRing A] [Algebra (toralInvariants k P) A]

/-- A single lift over the regular locus determines a point of the fixed Weil restriction. -/
theorem evalPoint_injective (hg : GoodCharacteristic k b)
    (x : toralAlgebra k X →ₐ[toralInvariants k P] A)
    (hu : IsUnit (algebraMap (toralInvariants k P) A (rootDiscriminant k P))) :
    Function.Injective (evalPoint P x) := by
  classical
  have : Finite P.weylGroup := (weylOrderUnit k I X Y P b hg).1
  let := Fintype.ofFinite P.weylGroup
  intro y y' h
  apply Subtype.ext
  apply MonoidHom.ext
  intro l
  apply Units.ext
  apply sub_eq_zero.mp
  apply eval_translates_zero (toralInvariantAction k P) _ (toralInvariantAction_fixed k P)
    (rootDiscriminant k P) hu (fun w hw => ?_) (evalAt P x) (fun a => by simp)
  · intro w
    rw [map_sub, map_sub, sub_eq_zero]
    have hs := DFunLike.congr_fun h (.ofAdd (Local.characterAction P w l.toAdd))
    let ev := Units.map (evalAt P x).toMonoidHom
    have hl := congrArg ev (y.property w l.toAdd)
    have hr := congrArg ev (y'.property w l.toAdd)
    exact congrArg Units.val (hl.symm.trans (hs.trans hr))
  · obtain ⟨i, hi⟩ := toralWeylFree k I X Y P b hg w hw
    exact rootDiscriminant_mem_of_root_mem k P hi

end Langlands.Ngo.Cameral
