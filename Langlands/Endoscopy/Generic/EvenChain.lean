import Langlands.Endoscopy.Generic.EvenOrbit

/-! # Rational coordinates of the long even orthogonal string -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal
open scoped _root_.Matrix

/-- The regular nilpotent traverses the standard hyperbolic vectors via a
nonisotropic vector of the middle plane, after special orthogonal conjugacy. -/
def EvenChainStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] (k : ℕ) (d : Fˣ) (x : lieSpace (k+1) d),
    IsNilpotent x.val → x.val ^ (2*(k+1)) ≠ 0 →
    ∃ (g : evenPoints (k+1) d) (w : Space (k+1) F),
      let Y := (g.val⁻¹).val * x.val * g.val.val
      let e := fun i : Fin (k+1) => (Pi.single (.inl (some i)) 1 : Space (k+1) F)
      let f := fun i : Fin (k+1) => (Pi.single (.inr (some i)) 1 : Space (k+1) F)
      (∀ i, w (.inl (some i)) = 0) ∧ (∀ i, w (.inr (some i)) = 0) ∧
      form (k+1) d w w ≠ 0 ∧ (∀ i : Fin k, Y *ᵥ e i.castSucc = e i.succ) ∧
      Y *ᵥ e (Fin.last k) = w ∧ Y *ᵥ w = -(form (k+1) d w w) • f (Fin.last k) ∧
      (∀ i : Fin k, Y *ᵥ f i.succ = -f i.castSucc) ∧ Y *ᵥ f 0 = 0

end Langlands.Endoscopy.Generic
