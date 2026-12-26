import Langlands.GroupScheme.Torus.BoundedTranslation

/-! # Normalization by a torus using dual homogeneous families -/

noncomputable section
universe u
open CategoryTheory
open Langlands.CommutativeAlgebra.StronglyGraded

namespace Langlands.GroupScheme.CharacterAction
namespace BoundedTranslation

variable {L : Type u} [Field L] (O : ValuationSubring L) (B : Subring (ℕ → L))
  (hB : ∀ z : ℕ → L, (∀ i, z i ∈ O) → z ∈ B)

include hB in
private theorem select {r : ℕ} (x : Fin r → ℕ → L) (j : ℕ → Fin r)
    (hx : ∀ k, x k ∈ B) : (fun i => x (j i) i) ∈ B := by
  let e : Fin r → ℕ → L := fun k i => if j i = k then 1 else 0
  have he (k : Fin r) : e k ∈ B := by
    apply hB
    intro i
    dsimp [e]
    split <;> simp
  have eq : (fun i => x (j i) i) = ∑ k, e k * x k := by
    funext i
    simp [Finset.sum_apply, e]
  rw [eq]
  exact B.sum_mem fun k _ => B.mul_mem (he k) (hx k)

include hB in
private theorem divisor {r : ℕ} (x y : Fin r → ℕ → L) (h : ∑ k, x k * y k = 1) :
    ∃ d : (ℕ → L)ˣ, (∀ k, x k * (↑(d⁻¹) : ℕ → L) ∈ B) ∧
      ∀ z : ℕ → L, (∀ k, z * x k ∈ B) → z * (d : ℕ → L) ∈ B := by
  have hne (i : ℕ) : ∃ k, x k i ≠ 0 := by
    by_contra! he
    have hh := congrFun h i
    simp [Finset.sum_apply, he] at hh
  have : Nonempty (Fin r) := ⟨(hne 0).choose⟩
  choose j hj hm using fun i => Finset.univ.exists_max_image
    (fun k => O.valuation (x k i)) Finset.univ_nonempty
  have hu : IsUnit (fun i => x (j i) i) := by
    apply Pi.isUnit_iff.mpr
    intro i
    obtain ⟨k, hk⟩ := hne i
    apply isUnit_iff_ne_zero.mpr
    intro hz
    obtain ⟨a, ha⟩ := (O.valuation_le_iff _ _).mp (hm i k (Finset.mem_univ _))
    exact hk (ha.symm.trans (by rw [hz, mul_zero]))
  obtain ⟨d, hd⟩ := hu
  refine ⟨d, fun k => hB _ (fun i => ?_), fun z hz => ?_⟩
  · obtain ⟨a, ha⟩ := (O.valuation_le_iff _ _).mp (hm i k (Finset.mem_univ _))
    have he : (x k * (↑(d⁻¹) : ℕ → L)) i = (a : L) := by
      rw [Pi.mul_apply, ← ha, mul_assoc]
      have eq := congrFun d.val_inv i
      rw [Pi.mul_apply, hd, Pi.one_apply] at eq
      change x (j i) i * (↑(d⁻¹) : ℕ → L) i = 1 at eq
      rw [eq, mul_one]
    exact he.symm ▸ a.property
  · rw [hd]
    exact select O B hB (fun k => z * x k) j hz

variable {A M : Type u} [CommRing A] [AddCommGroup M]
  {c : A →+* AddMonoidAlgebra A M} (hs : IsStrong (c := c)) (g : A →+* (ℕ → L))
  (hg : ∀ z ∈ degreeZero (c := c), g z ∈ B)

include hs hB hg in
private theorem balance (m : M) :
    ∃ d : (ℕ → L)ˣ, (∀ z ∈ component (c := c) m, g z * (d : ℕ → L) ∈ B) ∧
      ∀ z ∈ component (c := c) (-m), g z * (↑(d⁻¹) : ℕ → L) ∈ B := by
  obtain ⟨r, x, y, hx, hy, he⟩ := hs m
  have hm : ∑ k, g (y k) * g (x k) = 1 := by
    simpa only [map_sum, map_mul, map_one, mul_comm] using congrArg g he
  obtain ⟨d, hd, ht⟩ := divisor O B hB (fun k => g (y k)) (fun k => g (x k)) hm
  refine ⟨d, fun z hz => ht (g z) (fun k => ?_), fun z hz => ?_⟩
  · rw [← map_mul]
    have h := mul_mem_component hz (hy k)
    rw [add_neg_cancel] at h
    exact hg _ h
  · have eq : g z * (↑(d⁻¹) : ℕ → L) =
        ∑ k, g (z * x k) * (g (y k) * (↑(d⁻¹) : ℕ → L)) := by
      simp only [map_mul, mul_assoc]
      rw [← Finset.mul_sum]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      have e : ∑ k, g (x k) * g (y k) = 1 := by
        simpa only [map_sum, map_mul, map_one] using congrArg g he
      rw [e, one_mul]
    rw [eq]
    apply B.sum_mem
    intro k _
    have h := mul_mem_component hz (hx k)
    rw [neg_add_cancel] at h
    exact B.mul_mem (hg _ h) (hd k)

include hs hB hg in
private theorem balance_pow (m : M) (n : ℕ)
    (hn : ∀ x : (ℕ → L)ˣ, ∃ y : (ℕ → L)ˣ,
      ((y ^ n * x⁻¹ : (ℕ → L)ˣ) : ℕ → L) ∈ B ∧ ((x * (y ^ n)⁻¹ : (ℕ → L)ˣ) : ℕ → L) ∈ B) :
    ∃ d : (ℕ → L)ˣ, (∀ z ∈ component (c := c) m, g z * (↑(d ^ n) : ℕ → L) ∈ B) ∧
      ∀ z ∈ component (c := c) (-m), g z * (↑((d ^ n)⁻¹) : ℕ → L) ∈ B := by
  obtain ⟨x, hx, hx'⟩ := balance O B hB hs g hg m
  obtain ⟨d, hd, hd'⟩ := hn x
  refine ⟨d, fun z hz => ?_, fun z hz => ?_⟩
  · have e := B.mul_mem (hx z hz) hd
    rwa [mul_assoc, ← Units.val_mul, mul_comm (d ^ n), mul_inv_cancel_left] at e
  · have e := B.mul_mem (hx' z hz) hd'
    rwa [mul_assoc, ← Units.val_mul, inv_mul_cancel_left] at e

private def Good (c : A →+* AddMonoidAlgebra A M) (m : M) : Prop :=
  ∀ z ∈ component (c := c) m, g z ∈ B

include hs in
private theorem good_add {m p : M} (hm : Good B g c m) (hp : Good B g c p) :
    Good B g c (m + p) := by
  intro z hz
  obtain ⟨r, x, y, hx, hy, he⟩ := hs m
  have e : g z = ∑ i, g (x i) * g (z * y i) := by
    calc
      g z = g (z * ∑ i, x i * y i) := by rw [he, mul_one]
      _ = _ := by
        rw [Finset.mul_sum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_left_comm, map_mul]
  rw [e]
  apply B.sum_mem
  intro i _
  have h := mul_mem_component hz (hy i)
  rw [add_comm m p, add_assoc, add_neg_cancel, add_zero] at h
  exact B.mul_mem (hm _ (hx i)) (hp _ h)

include hs hg in
private theorem good_all {ι : Type*} (b : Module.Basis ι ℤ M)
    (hb : ∀ i, Good B g c (b i) ∧ Good B g c (-(b i))) : ∀ m, Good B g c m := by
  let H : AddSubgroup M := {
    carrier := {m | Good B g c m ∧ Good B g c (-m)}
    zero_mem' := ⟨hg, by rw [neg_zero]; exact hg⟩
    add_mem' := by
      intro m p hm hp
      refine ⟨good_add B hs g hm.1 hp.1, ?_⟩
      rw [neg_add]
      exact good_add B hs g hm.2 hp.2
    neg_mem' := by
      intro m hm
      exact ⟨hm.2, by rw [neg_neg]; exact hm.1⟩ }
  have he : Submodule.span ℤ (Set.range b) ≤ H.toIntSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hb i
  rw [b.span_eq] at he
  intro m
  have hm : m ∈ H := he (show m ∈ (⊤ : Submodule ℤ M) from trivial)
  exact hm.1

end BoundedTranslation
open BoundedTranslation

private theorem eval_homogeneous {R : CommRingCat.{u}} {M : Type u} [AddCommGroup M]
    {A C : CommAlgCat.{u} R} (a : Action (M := M) A) (t : Multiplicative M →* Cˣ)
    (g : A ⟶ C) (m : M) (z : A) (hz : z ∈ component (c := (coaction a).hom.toRingHom) m) :
    (a.act t g).hom z = g.hom z * (t (.ofAdd m) : C) := by
  rw [act_eq_coaction_evaluate]
  change (evaluate g t).hom ((coaction a).hom z) = _
  change (coaction a).hom z = AddMonoidAlgebra.single m z at hz
  rw [hz, evaluate_single]

/-- Normalize the values in the degrees of a basis and their opposites, then
use the strong grading to obtain boundedness on all functions. -/
theorem boundedTranslation : BoundedTranslationStatement.{u} := by
  intro R M _ _ A a hs L _ _ O B n hB hn g hg
  let b := Module.Free.chooseBasis ℤ M
  choose d hd hd' using fun i => balance_pow O B hB hs g.hom.toRingHom hg (b i) n hn
  let f : M →ₗ[ℤ] Additive (ℕ → L)ˣ := b.constr ℤ fun i => Additive.ofMul (d i)
  let t : Multiplicative M →* (ℕ → L)ˣ := {
    toFun := fun m => (f m.toAdd).toMul
    map_one' := by change (f 0).toMul = 1; rw [map_zero]; rfl
    map_mul' := by
      intro m p
      change (f (m.toAdd + p.toAdd)).toMul = _
      rw [map_add]
      rfl }
  have ht (i) : t (.ofAdd (b i)) = d i := by
    change (f (b i)).toMul = _
    rw [show f (b i) = _ from b.constr_basis ℤ (fun j => Additive.ofMul (d j)) i]
    rfl
  let p := (a.act (t ^ n) g).hom.toRingHom
  have hp : ∀ z ∈ degreeZero (c := (coaction a).hom.toRingHom), p z ∈ B := by
    intro z hz
    change (a.act (t ^ n) g).hom z ∈ B
    rw [eval_homogeneous a _ _ 0 z hz, ofAdd_zero, map_one, Units.val_one, mul_one]
    exact hg z hz
  have hb (i) : Good B p (coaction a).hom.toRingHom (b i) ∧
      Good B p (coaction a).hom.toRingHom (-b i) := by
    constructor
    · intro z hz
      change (a.act (t ^ n) g).hom z ∈ B
      rw [eval_homogeneous a _ _ _ z hz, MonoidHom.pow_apply, ht]
      exact hd i z hz
    · intro z hz
      change (a.act (t ^ n) g).hom z ∈ B
      rw [eval_homogeneous a _ _ _ z hz, ofAdd_neg, map_inv, MonoidHom.pow_apply, ht]
      exact hd' i z hz
  refine ⟨t, fun z => ?_⟩
  change p z ∈ B
  rw [← sum_projection (isGrading_coaction a) z, map_sum]
  exact B.sum_mem fun m _ => good_all B hs p hp b hb m _
    (projection_mem (isGrading_coaction a) m z)

end Langlands.GroupScheme.CharacterAction
