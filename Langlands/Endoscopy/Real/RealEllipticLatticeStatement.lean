import Langlands.Endoscopy.Real.RealEllipticComponentStatement
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-! # The two dual integral lattices on the elliptic sign blocks -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EllipticDiscriminant EllipticConnected EllipticCohomology

namespace EllipticLattice

variable {m : ℕ} {r : PairSigns m}

abbrev Lattice (m : ℕ) := Fin m → ℤ
abbrev Signed (r : PairSigns m) := Roots r ⊕ Roots r
abbrev Datum (r : PairSigns m) := RootDatum (Signed r) (Lattice m) (Lattice m)

def axis (i : Fin m) : Lattice m := Pi.single i 1

/-- Negative roots in the lower chamber. The final coefficient is one on the
orthogonal side and two on the symplectic side. -/
def lowerVector (d : ℤ) : Orbits m → Lattice m
  | .inl (.inl p) => axis p.val.2 - axis p.val.1
  | .inl (.inr p) => -(axis p.val.1 + axis p.val.2)
  | .inr i => -(d • axis i)

def vector (d : ℤ) : Signed r → Lattice m
  | .inl o => lowerVector d o.val
  | .inr o => -lowerVector d o.val

/-- Ordinary coordinates of the ambient torus suffice to evaluate either lattice. -/
def evaluate (a : Points m) (v : Lattice m) : ℂˣ := ∏ i, a (some i) ^ v i

theorem evaluate_axis (a : Points m) (i : Fin m) : evaluate a (axis i) = a (some i) := by
  simp [evaluate, axis, Pi.single_apply]

theorem evaluate_add (a : Points m) (u v : Lattice m) :
    evaluate a (u + v) = evaluate a u * evaluate a v := by
  simp [evaluate, zpow_add, Finset.prod_mul_distrib]

theorem evaluate_neg (a : Points m) (u : Lattice m) : evaluate a (-u) = (evaluate a u)⁻¹ := by
  simp [evaluate]

theorem evaluate_sub (a : Points m) (u v : Lattice m) :
    evaluate a (u - v) = evaluate a u / evaluate a v := by
  rw [sub_eq_add_neg, evaluate_add, evaluate_neg, div_eq_mul_inv]

/-- The doubled axial roots give precisely the orbit products in the symplectic denominator. -/
theorem lower_two (a : Points m) (o : Orbits m) :
    (evaluate a (lowerVector 2 o)).val = orbitValue a o := by
  rcases o with (p|p)|i
  · rw [lowerVector, evaluate_sub, evaluate_axis, evaluate_axis]; rfl
  · rw [lowerVector, evaluate_neg, evaluate_add, evaluate_axis, evaluate_axis]; rfl
  · rw [lowerVector, two_smul ℤ, evaluate_neg, evaluate_add, evaluate_axis]
    simp [orbitValue, sq]

theorem lower_one (a : Points m) (i : Fin m) :
    evaluate a (lowerVector 1 (.inr i)) = (a (some i))⁻¹ := by
  rw [lowerVector, one_smul, evaluate_neg, evaluate_axis]

/-- Full lattices with their coordinate pairing, including the positive system. -/
def Realizes (P : Datum r) : Prop :=
  (∀ x y, P.toLinearMap x y = ∑ i, x i * y i) ∧
  (∀ j, P.root j = vector 1 j) ∧ (∀ j, P.coroot j = vector 2 j) ∧
  P.IsReduced ∧ ∃ B : P.Base, ∀ j, B.IsPos j ↔ j ∈ Set.range Sum.inr

/-- The axial index with positive sign. -/
def short (r : PairSigns m) (i : Fin m) : Signed r := .inr ⟨.inr i, rfl⟩

open Weil.Archimedean RealWeil

theorem section_conj (b : EvenOrthogonal.Half m → ℕ) (γ : RealWeil) (a : Points m) :
    ellipticSection b γ * SemidirectProduct.inl a * (ellipticSection b γ)⁻¹ =
      SemidirectProduct.inl (ellipticAction m γ a) := by
  rw [mul_inv_eq_iff_eq_mul, SemidirectProduct.ext_iff]
  change ((ellipticSection b γ).left * ellipticAction m γ a =
    ellipticAction m γ a * (ellipticSection b γ).left ∧ γ * 1 = 1 * γ)
  exact ⟨mul_comm _ _, by simp⟩

namespace Realizes

variable {P : Datum r} (h : Realizes P)

include h

theorem short_root (i : Fin m) : P.root (short r i) = axis i := by
  rw [h.2.1]
  simp [short, vector, lowerVector]

theorem short_coroot (i : Fin m) : P.coroot (short r i) = (2 : ℤ) • axis i := by
  rw [h.2.2.1]
  simp only [short, vector, lowerVector, neg_neg]

theorem span_root : Submodule.span ℤ (Set.range P.root) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℤ (Fin m)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨short r i, by rw [h.short_root, Pi.basisFun_apply]; rfl⟩

theorem dual_value (a : Points m) (o : Roots r) :
    (evaluate a (P.flip.root (.inl o))).val = values r a o := by
  change (evaluate a (P.coroot (.inl o))).val = orbitValue a o.val
  rw [h.2.2.1]
  exact lower_two a o.val

theorem short_action (i : Fin m) (x : Lattice m) (j : Fin m) :
    P.reflection (short r i) x j = if j = i then -(x j) else x j := by
  change (x - P.toLinearMap x (P.coroot (short r i)) • P.root (short r i)) j = _
  rw [h.short_coroot, h.short_root, h.1]
  by_cases hj : j = i
  · subst j
    simp [axis, Pi.single_apply, mul_ite]
    ring
  · simp [axis, Pi.single_apply, hj]

/-- Reflections in a subset of the short roots change exactly the indicated signs. -/
theorem sign_changes (s : Finset (Fin m)) :
    ∃ w : P.weylGroup, ∀ (x : Lattice m) (j : Fin m), (w • x) j = if j ∈ s then -(x j) else x j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨RootPairing.weylGroup.ofIdx P (short r i) * w, fun x j => ?_⟩
    rw [mul_smul, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      h.short_action, hw]
    by_cases hj : j = i
    · simp [hj,hi]
    · simp [hj]

theorem inversion : ∃ w : P.weylGroup, ∀ x : Lattice m, w • x = -x := by
  obtain ⟨w,hw⟩ := h.sign_changes Finset.univ
  exact ⟨w, fun x => funext fun j => by simp [hw]⟩

/-- A single Weyl correction removes the action of each Weil element on every
ordinary character, for all choices of the torus exponents. -/
theorem corrected (γ : RealWeil) :
    ∃ w : P.weylGroup, ∀ (b : EvenOrthogonal.Half m → ℕ) (a : Points m) (x : Lattice m),
      evaluate (ellipticSection b γ * SemidirectProduct.inl a * (ellipticSection b γ)⁻¹).left
        (w • x) = evaluate a x := by
  cases hg : γ.parity with
  | false =>
    refine ⟨1, fun b a x => ?_⟩
    rw [section_conj, ellipticAction_apply]
    simp [hg]
  | true =>
    obtain ⟨w,hw⟩ := h.inversion
    refine ⟨w, fun b a x => ?_⟩
    rw [section_conj, ellipticAction_apply, hw]
    simp [hg, evaluate]

end Realizes

end EllipticLattice

open EllipticLattice

/-- Existence of the reduced based integral datum of the two orthogonal sign blocks. -/
def RealEllipticLatticeStatement : Prop :=
  ∀ (m : ℕ) (r : PairSigns m), ∃ P : Datum r, Realizes P


end Langlands.Endoscopy.Real
