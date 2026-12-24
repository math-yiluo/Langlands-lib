import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketProjection
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The ordinary elliptic count over endoscopic lifts -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open MulAction

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe u v e d g

/-- Lifts on the endoscopic side, with the outer actions and the identification
of the set of orbits. The ambient component group is written additively. -/
structure EllipticOrbits (E : Type e) (C : Type d) (Γ : Type g) [AddCommGroup Γ] where
  Outer : E → Type u
  [group : ∀ j, Group (Outer j)]
  [finite : ∀ j, Finite (Outer j)]
  Lift : E → Type v
  [lifts : ∀ j, Fintype (Lift j)]
  [act : ∀ j, MulAction (Outer j) (Lift j)]
  index : (Σ j, orbitRel.Quotient (Outer j) (Lift j)) ≃ C × Γ
  center : E → ℕ
  parts : ∀ j, Lift j → ℕ
  proj : ∀ j, Lift j → Multiplicative Γ →* Outer j
  image : ∀ j p, (proj j p).range = stabilizer (Outer j) p
  kernel : ∀ j p, Nat.card (proj j p).ker = center j * parts j p

attribute [instance] EllipticOrbits.group EllipticOrbits.finite EllipticOrbits.lifts EllipticOrbits.act

namespace EllipticOrbits
variable {E : Type e} {C : Type d} {Γ : Type g} [AddCommGroup Γ] [Fintype Γ]
    (A : EllipticOrbits.{u,v} E C Γ)

/-- The orbit of a lift points to one of the barred elements. -/
def element (j : E) (p : A.Lift j) : Γ :=
  (A.index ⟨j,Quotient.mk'' p⟩).2

/-- The ordinary endoscopic coefficient in the normalization with trivial κ. -/
def weight (j : E) : ℂ := (A.center j : ℂ)⁻¹ * (Nat.card (A.Outer j) : ℂ)⁻¹

theorem orders (j : E) (p : A.Lift j) :
    Nat.card (A.Outer j) * (A.center j * A.parts j p) =
      Nat.card (orbit (A.Outer j) p) * Fintype.card Γ := by
  have h : Fintype.card Γ = Nat.card (stabilizer (A.Outer j) p) * (A.center j * A.parts j p) := by
    rw [← A.image, ← A.kernel, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange
      (A.proj j p)).toEquiv, ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Multiplicative.ofAdd : Γ ≃ Multiplicative Γ)
  rw [h, ← mul_assoc (Nat.card (orbit (A.Outer j) p)),
    ← Nat.card_prod, Nat.card_congr (orbitProdStabilizerEquivGroup (A.Outer j) p)]

private theorem one_lift (j : E) (p : A.Lift j) :
    A.weight j * (A.parts j p : ℂ)⁻¹ =
      (Nat.card (orbit (A.Outer j) p) : ℂ)⁻¹ * (Fintype.card Γ : ℂ)⁻¹ := by
  have h := congrArg (Nat.cast : ℕ → ℂ) (A.orders j p)
  simp only [Nat.cast_mul] at h
  unfold weight
  rw [← mul_inv, ← mul_inv, ← mul_inv, ← h]
  ring

private theorem one_orbit (j : E) (x : orbitRel.Quotient (A.Outer j) (A.Lift j))
    (f : Γ → ℂ) :
    ∑ p : x.orbit, A.weight j * ((A.parts j p.val : ℂ)⁻¹ * f (A.element j p.val)) =
      (Fintype.card Γ : ℂ)⁻¹ * f (A.index ⟨j,x⟩).2 := by
  have he (p : x.orbit) : Quotient.mk'' p.val = x := orbitRel.Quotient.mem_orbit.mp p.property
  have hx : (Nat.card x.orbit : ℂ) ≠ 0 := by
    have : Nonempty x.orbit := x.nonempty_orbit.to_subtype
    exact_mod_cast Nat.card_pos.ne'
  calc
    _ = ∑ _p : x.orbit, (Nat.card x.orbit : ℂ)⁻¹ *
        ((Fintype.card Γ : ℂ)⁻¹ * f (A.index ⟨j,x⟩).2) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have ho : orbit (A.Outer j) p.val = x.orbit := congrArg orbitRel.Quotient.orbit (he p)
      rw [← mul_assoc, A.one_lift, ho, element, he p, mul_assoc]
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
        ← mul_assoc,mul_inv_cancel₀ hx,one_mul]

variable [Fintype E] [Fintype C]

/-- Regroup stable lifts into a sum over copies and ambient components. -/
theorem regroup (f : Γ → ℂ) :
    ∑ j, A.weight j * ∑ p : A.Lift j, (A.parts j p : ℂ)⁻¹ * f (A.element j p) =
      (Fintype.card C : ℂ) * ((Fintype.card Γ : ℂ)⁻¹ * ∑ s, f s) := by
  let g := fun z : C × Γ => (Fintype.card Γ : ℂ)⁻¹ * f z.2
  calc
    _ = ∑ z, g (A.index z) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      calc
        _ = ∑ x : orbitRel.Quotient (A.Outer j) (A.Lift j),
            ∑ p : x.orbit, A.weight j * ((A.parts j p.val : ℂ)⁻¹ * f (A.element j p.val)) := by
          rw [← Fintype.sum_sigma']
          exact Fintype.sum_equiv (selfEquivSigmaOrbits' (A.Outer j) (A.Lift j)) _ _ (fun _ => rfl)
        _ = _ := Finset.sum_congr rfl fun x _ => A.one_orbit j x f
    _ = ∑ z, g z := Equiv.sum_comp A.index g
    _ = _ := by
      simp only [g,Fintype.sum_prod_type,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul]
      exact mul_left_comm _ _ _

/-- Translate the endoscopic variable by the distinguished component. -/
theorem project (ε : AddChar Γ ℂ) (s₀ : Γ) (Z : Γ → ℂ)
    (htwo : ∀ s : Γ, s + s = 0) :
    ∑ j, A.weight j * ∑ p : A.Lift j, (A.parts j p : ℂ)⁻¹ *
        (ε (s₀ + A.element j p) * Z (s₀ + A.element j p)) = projectedTrace C ε Z := by
  have hi (s : Γ) : -s = s := neg_eq_of_add_eq_zero_left (htwo s)
  rw [A.regroup (fun x => ε (s₀ + x) * Z (s₀ + x)), projectedTrace]
  simp_rw [hi]
  exact congrArg (fun z => (Fintype.card C : ℂ) * ((Fintype.card Γ : ℂ)⁻¹ * z))
    (Equiv.sum_comp (Equiv.addLeft s₀) (fun x => ε x * Z x))

end EllipticOrbits
end Langlands.Endoscopy.GlobalPacket.Exhaustion
