import Langlands.Group.CoprimeNilpotentCocycle
import Mathlib.Algebra.Group.Action.End

/-! # Fixed points in invariant nilpotent orbits -/

universe u v w

namespace Langlands.Group.CoprimeNilpotentCocycle

open Subgroup

private theorem smul_eq_smul_iff {A : Type v} [CommGroup A] {X : Type w} [MulAction A X]
    (x : X) (a b : A) :
    (a : A ⧸ MulAction.stabilizer A x) = b ↔ a • x = b • x := by
  rw [QuotientGroup.eq]
  change (a⁻¹ * b) • x = x ↔ a • x = b • x
  rw [mul_smul, inv_smul_eq_iff]
  exact eq_comm

private theorem exists_fixed_of_commGroup {F : Type u} [Group F] [Finite F]
    {A : Type v} [CommGroup A] {X : Type w} [MulAction A X]
    {n : ℕ} (hn : ∀ a : A, a ^ n = 1) (hcop : Nat.Coprime (Nat.card F) n)
    (φ : F → MulAut A) (ρ : F →* Function.End X)
    (hcompat : ∀ f a x, ρ f (a • x) = φ f a • ρ f x)
    (x : X) (hx : ∀ f, ∃ a : A, ρ f x = a • x) :
    ∃ a : A, ∀ f, ρ f (a • x) = a • x := by
  classical
  choose c hc using hx
  let Z := MulAction.stabilizer A x
  let q := QuotientGroup.mk' Z
  have hst (f : F) : Z ≤ Z.comap (φ f).toMonoidHom := by
    intro a ha
    change (φ f a) • x = x
    change a • x = x at ha
    apply smul_left_cancel (c f)
    rw [← mul_smul, mul_comm, mul_smul, ← hc, ← hcompat, ha]
  let ψ (f : F) : A ⧸ Z →* A ⧸ Z := QuotientGroup.map Z Z (φ f).toMonoidHom (hst f)
  have hψ (f : F) (a : A) : ψ f (q a) = q (φ f a) := rfl
  have hnq (b : A ⧸ Z) : b ^ n = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Z b
    rw [← map_pow, hn, map_one]
  have hqc (f g : F) : q (c (f * g)) = q (c f) * ψ f (q (c g)) := by
    rw [hψ, ← map_mul]
    apply (smul_eq_smul_iff x _ _).mpr
    rw [← hc, map_mul]
    change ρ f (ρ g x) = (c f * φ f (c g)) • x
    rw [hc g, hcompat, hc f, ← mul_smul, mul_comm]
  obtain ⟨b, hb⟩ := abelian ψ hnq hcop (q ∘ c) hqc
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Z b
  refine ⟨a, fun f => ?_⟩
  rw [hcompat, hc, ← mul_smul]
  apply (smul_eq_smul_iff x _ _).mp
  change q (φ f a * c f) = q a
  rw [map_mul, ← hψ f a]
  rw [show q (c f) = q a * (ψ f (q a))⁻¹ from hb f]
  rw [mul_left_comm, mul_inv_cancel, mul_one]

private theorem exists_fixed_of_transitive {F : Type u} [Group F] [Finite F]
    {N : Type v} [Group N] [Group.IsNilpotent N] {n : ℕ}
    (hn : ∀ a : N, a ^ n = 1) (hcop : Nat.Coprime (Nat.card F) n)
    {X : Type w} [MulAction N X] (φ : F → MulAut N) (ρ : F →* Function.End X)
    (hcompat : ∀ f a x, ρ f (a • x) = φ f a • ρ f x)
    (x₀ : X) (htrans : ∀ x : X, ∃ a : N, a • x₀ = x) :
    ∃ x : X, ∀ f, ρ f x = x := by
  revert φ ρ hcompat x₀ htrans
  revert X
  refine Group.nilpotent_center_quotient_ind
    (P := fun N _ _ => (∀ a : N, a ^ n = 1) →
      ∀ {X : Type w} [MulAction N X] (φ : F → MulAut N) (ρ : F →* Function.End X),
      (∀ f a x, ρ f (a • x) = φ f a • ρ f x) →
      ∀ x₀ : X, (∀ x : X, ∃ a : N, a • x₀ = x) → ∃ x : X, ∀ f, ρ f x = x)
    N ?_ ?_ hn
  · intro N _ _ _ X _ φ ρ hcompat x₀ htrans
    refine ⟨x₀, fun f => ?_⟩
    obtain ⟨a, ha⟩ := htrans (ρ f x₀)
    rw [Subsingleton.elim a 1, one_smul] at ha
    exact ha.symm
  · intro N _ _ ih hn X _ φ ρ hcompat x₀ htrans
    let Z := center N
    let Y := MulAction.orbitRel.Quotient Z X
    let π : X → Y := Quotient.mk''
    have hcen (f : F) (z : Z) : φ f (z : N) ∈ Z := by
      rw [← SetLike.mem_coe, coe_center]
      exact MulEquivClass.apply_mem_center (φ f) z.2
    let φZ (f : F) : MulAut Z :=
      ((φ f).subgroupMap Z).trans (MulEquiv.subgroupCongr (map_center_eq (φ f)))
    have hcomm (a : N) (z : Z) (x : X) : a • (z • x) = z • (a • x) := by
      change a • ((z : N) • x) = (z : N) • (a • x)
      rw [← mul_smul, ← mul_smul, z.2.comm a]
    let τ : N →* Function.End Y :=
      { toFun := fun a => Quotient.map' (a • ·) (by
          rintro x y ⟨z, rfl⟩
          exact ⟨z, (hcomm a z y).symm⟩)
        map_one' := funext (fun x => Quotient.inductionOn' x (fun y =>
          congrArg π (one_smul N y)))
        map_mul' := fun a b => funext (fun x => Quotient.inductionOn' x (fun y =>
          congrArg π (mul_smul a b y))) }
    have hZker : Z ≤ τ.ker := by
      intro z hz
      apply funext
      intro x
      induction x using Quotient.inductionOn' with
      | h x => exact Quotient.sound' ⟨⟨z, hz⟩, rfl⟩
    let : MulAction (N ⧸ Z) Y := MulAction.ofEndHom (QuotientGroup.lift Z τ hZker)
    let ρY : F →* Function.End Y :=
      { toFun := fun f => Quotient.map' (ρ f) (by
          rintro x y ⟨z, rfl⟩
          exact ⟨⟨φ f z, hcen f z⟩, (hcompat f z y).symm⟩)
        map_one' := funext (fun x => Quotient.inductionOn' x (fun y =>
          congrArg π (congrFun (map_one ρ) y)))
        map_mul' := fun f g => funext (fun x => Quotient.inductionOn' x (fun y =>
          congrArg π (congrFun (map_mul ρ f g) y))) }
    let ψ (f : F) : MulAut (N ⧸ Z) :=
      QuotientGroup.congr Z Z (φ f) (map_center_eq (φ f))
    have hnq (b : N ⧸ Z) : b ^ n = 1 := by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Z b
      rw [← map_pow, hn, map_one]
    have hcompatY (f : F) (a : N ⧸ Z) (y : Y) :
        ρY f (a • y) = ψ f a • ρY f y := by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Z a
      exact Quotient.inductionOn' y (fun x => congrArg π (hcompat f a x))
    have htransY (y : Y) : ∃ a : N ⧸ Z, a • π x₀ = y := by
      induction y using Quotient.inductionOn' with
      | h x =>
        obtain ⟨a, rfl⟩ := htrans x
        exact ⟨QuotientGroup.mk' Z a, rfl⟩
    obtain ⟨y, hy⟩ := ih hnq ψ ρY hcompatY (π x₀) htransY
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective y
    let : CommGroup Z :=
      { Z.toGroup with mul_comm := fun a b => Subtype.ext (a.2.comm b) }
    have hx (f : F) : ∃ z : Z, ρ f x = z • x := by
      obtain ⟨z, hz⟩ := Quotient.exact' (hy f)
      exact ⟨z, hz.symm⟩
    obtain ⟨z, hz⟩ := exists_fixed_of_commGroup
      (fun z : Z => Subtype.ext (hn z)) hcop φZ ρ
      (fun f z x => hcompat f z x) x hx
    exact ⟨z • x, hz⟩

/-- In a stable orbit of a nilpotent group of exponent prime to the order of the finite
operator group, there is a point fixed by the operator group. -/
theorem exists_fixed_in_orbit {F : Type u} [Group F] [Finite F]
    {N : Type v} [Group N] [Group.IsNilpotent N]
    {X : Type w} [MulAction N X] {n : ℕ}
    (hn : ∀ a : N, a ^ n = 1) (hcop : Nat.Coprime (Nat.card F) n)
    (φ : F → MulAut N) (ρ : F →* Function.End X)
    (hcompat : ∀ f a x, ρ f (a • x) = φ f a • ρ f x)
    (x : X) (hx : ∀ f, ∃ a : N, ρ f x = a • x) :
    ∃ a : N, ∀ f, ρ f (a • x) = a • x := by
  let Y := MulAction.orbit N x
  let x₀ : Y := ⟨x, MulAction.mem_orbit_self x⟩
  have hstable (f : F) (y : Y) : ρ f (y : X) ∈ Y := by
    obtain ⟨a, ha⟩ := y.2
    obtain ⟨b, hb⟩ := hx f
    change a • x = (y : X) at ha
    refine ⟨φ f a * b, ?_⟩
    change (φ f a * b) • x = ρ f y
    rw [mul_smul, ← hb, ← hcompat, ha]
  let ρY : F →* Function.End Y :=
    { toFun := fun f y => ⟨ρ f y, hstable f y⟩
      map_one' := funext (fun y => Subtype.ext (congrFun (map_one ρ) (y : X)))
      map_mul' := fun f g => funext (fun y =>
        Subtype.ext (congrFun (map_mul ρ f g) (y : X))) }
  obtain ⟨y, hy⟩ := exists_fixed_of_transitive hn hcop φ ρY
    (fun f a y => Subtype.ext (hcompat f a y)) x₀ (fun y => by
      obtain ⟨a, ha⟩ := y.2
      exact ⟨a, Subtype.ext ha⟩)
  obtain ⟨a, ha⟩ := y.2
  change a • x = (y : X) at ha
  exact ⟨a, fun f => by rw [ha]; exact congrArg Subtype.val (hy f)⟩

end Langlands.Group.CoprimeNilpotentCocycle
