import Langlands.Endoscopy.Real.FiniteIsometryCentralizerStatement
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.Abel

/-! # The Cayley transform in a finite isometry centralizer -/

namespace Langlands.Endoscopy.Real

universe u v

section

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V] {ε : ℤˣ}
  (B : EpsilonHermitianForm (_root_.RingInvo.id F) ε V) (S : Set B.isometryGroup)

/-- Away from the spectrum of `X` and its negative, both linear factors are invertible.
The Cayley transform carries the minus factor to the plus factor. -/
private theorem exists_cayley (X : Module.End F V)
    (hX : ∀ x y, B (X x) y + B x (X y) = 0)
    (hS : ∀ s ∈ S, ∀ v, X (s.val v) = s.val (X v))
    (t : F) (ht : t ∉ spectrum F X ∪ spectrum F (-X)) :
    ∃ c : Subgroup.centralizer S, ∀ x, c.val.val (t • x - X x) = t • x + X x := by
  have hunit (Y : Module.End F V) (h : t ∉ spectrum F Y) :=
    (Module.End.isUnit_iff _).mp (spectrum.notMem_iff.mp h)
  let m := LinearEquiv.ofBijective _ (hunit X (fun h => ht (Or.inl h)))
  let p := LinearEquiv.ofBijective _ (hunit (-X) (fun h => ht (Or.inr h)))
  have hm (x : V) : m x = t • x - X x := rfl
  have hp (x : V) : p x = t • x + X x := sub_neg_eq_add _ _
  let c := m.symm.trans p
  have hc (x : V) : c (m x) = p x := by simp [c]
  have hiso : c ∈ B.isometryGroup := by
    intro v w
    obtain ⟨x, rfl⟩ := m.surjective v
    obtain ⟨y, rfl⟩ := m.surjective w
    have hmix : B (X x) (t • y) = -B (t • x) (X y) := by
      rw [B.map_smul_right, B.map_smul_left, RingInvo.conj_id_apply,
        eq_neg_of_add_eq_zero_left (hX x y), neg_mul, mul_comm]
    rw [hc, hc, hp, hp, hm, hm]
    simp only [B.map_add_left, B.map_add_right, B.map_sub_left, B.map_sub_right, hmix]
    abel
  have hcent : (⟨c, hiso⟩ : B.isometryGroup) ∈ Subgroup.centralizer S := by
    refine Subgroup.mem_centralizer_iff.mpr fun s hs => Subtype.ext (LinearEquiv.ext ?_)
    intro v
    obtain ⟨x, rfl⟩ := m.surjective v
    change s.val (c (m x)) = c (s.val (m x))
    rw [hc, hm, map_sub, map_smul, ← hS s hs, ← hm, hc, hp, hp, map_add, map_smul, hS s hs]
  refine ⟨⟨⟨c, hiso⟩, hcent⟩, fun x => ?_⟩
  change c (t • x - X x) = t • x + X x
  rw [← hm, hc, hp]

/-- A collision between two Cayley transforms forces the endomorphism to vanish. -/
private theorem skew_eq_zero [CharZero F] [FiniteDimensional F V]
    (hfin : Finite (Subgroup.centralizer S)) (X : Module.End F V)
    (hX : ∀ x y, B (X x) y + B x (X y) = 0)
    (hS : ∀ s ∈ S, ∀ v, X (s.val v) = s.val (X v)) : X = 0 := by
  let T := (spectrum F X ∪ spectrum F (-X))ᶜ
  have : Infinite T := Set.infinite_coe_iff.mpr
    ((Module.End.finite_spectrum X).union (Module.End.finite_spectrum (-X))).infinite_compl
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice fun t : T => exists_cayley B S X hX hS t t.property
  obtain ⟨t, u, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite c
  have htu : t.val ≠ u.val := fun h => hne (Subtype.ext h)
  have hu := hc u
  rw [← heq] at hu
  have hfix (x : V) : (c t).val.val x = x := by
    apply smul_right_injective V (sub_ne_zero.mpr htu)
    have he := congrArg₂ (· - ·) (hc t x) (hu x)
    rwa [← map_sub, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, ← sub_smul,
      map_smul] at he
  apply LinearMap.ext
  intro x
  change X x = 0
  rw [← smul_eq_zero_iff_right (two_ne_zero (α := F)), two_smul, ← neg_eq_iff_add_eq_zero]
  have he := hc t x
  rwa [hfix, sub_eq_add_neg, add_right_inj] at he

end

/-- If the isometry centralizer of `S` is finite, the only skew-adjoint map commuting
with `S` is zero. The centralizer is abelian of exponent dividing two. -/
theorem finiteIsometryCentralizer : FiniteIsometryCentralizerStatement.{u, v} := by
  intro F _ _ V _ _ _ ε B S hfin
  refine ⟨skew_eq_zero B S hfin, ?_⟩
  have hadj (f : B.isometryGroup) (x y : V) : B (f.val x) y = B x ((f⁻¹).val y) := by
    simpa only [EpsilonHermitianForm.isometryGroup_coe_inv_apply] using
      EpsilonHermitianForm.isometryGroup_apply f x ((f⁻¹).val y)
  have hcomm (g : Subgroup.centralizer S) (s : B.isometryGroup) (hs : s ∈ S) (x : V) :
      g.val.val (s.val x) = s.val (g.val.val x) :=
    congrArg (fun f : B.isometryGroup => f.val x)
      (Subgroup.mem_centralizer_iff.mp g.property s hs).symm
  have hinv (g : Subgroup.centralizer S) : g = g⁻¹ := by
    have hz : g.val.val.toLinearMap - (g⁻¹).val.val.toLinearMap = 0 := by
      apply skew_eq_zero B S hfin
      · intro x y
        change B (g.val.val x - (g.val⁻¹).val x) y + B x (g.val.val y - (g.val⁻¹).val y) = 0
        rw [B.map_sub_left, B.map_sub_right, hadj, hadj, inv_inv, sub_add_sub_cancel, sub_self]
      · intro s hs x
        change g.val.val (s.val x) - (g⁻¹).val.val (s.val x) = _
        rw [hcomm g s hs, hcomm g⁻¹ s hs, ← map_sub]
        rfl
    exact Subtype.ext (Subtype.ext (LinearEquiv.toLinearMap_injective (sub_eq_zero.mp hz)))
  constructor
  · intro g
    rw [pow_two, ← eq_inv_iff_mul_eq_one]
    exact hinv g
  · refine ⟨⟨fun g h => ?_⟩⟩
    rw [hinv (g * h), mul_inv_rev, ← hinv h, ← hinv g]

end Langlands.Endoscopy.Real
