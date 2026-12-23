import Langlands.Endoscopy.Tempered.PfaffianSumStatement
import Langlands.Endoscopy.Generic.EvenOrbit
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # A transverse frame on the even orthogonal Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal
open _root_.Matrix Generic Tempered Filter
open scoped _root_.Topology Matrix.Norms.Elementwise

/-- Pair the two copies of the half index, including the two central lines. -/
def evenPairs (m : ℕ) : Option (Fin m) × Bool ≃ Index m where
  toFun p := if p.2 then Sum.inr p.1 else Sum.inl p.1
  invFun := Sum.elim (fun j => (j, false)) (fun j => (j, true))
  left_inv := by rintro ⟨j, _ | _⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- Degrees of the Pfaffian gradient and the odd powers. -/
def evenDegree (m : ℕ) (j : Option (Fin m)) : ℕ := j.elim m (fun i => 2*i.val + 1)

/-- The paired sum and the first `m` even trace powers. -/
def evenInvariant {F : Type} [Field F] {m : ℕ} {d : Fˣ} (x : lieSpace m d)
    (j : Option (Fin m)) : F :=
  j.elim (pfaffianSum (evenPairs m) (gram m d * x.val))
    (fun i => trace (x.val ^ (2*i.val + 1 + 1)))

/-- On the regular nilpotent locus the Pfaffian and traces have surjective
strict differential with kernel the orbit directions. Their trace gradients,
with the trace powers divided by their degrees, span nearby centralizers. -/
def EvenPowerFrameStatement : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    (m : ℕ) (d : Fˣ),
    letI := evenAdjoint m d
    let Y := lieSpace m d
    let χ := evenInvariant (m := m) (d := d)
    let J := Option (Fin m)
    Continuous χ ∧ (∀ (g : evenPoints m d) x, χ (g • x) = χ x) ∧
    (∀ (u : Fˣ) x y, χ x = χ y → χ (u • x) = χ (u • y)) ∧
    (∑ j, 2 * evenDegree m j) = 2*m*(m+1) ∧
    ∃ C : Y → (J → F) →L[F] Y, Continuous C ∧
      (∀ (g : evenPoints m d) x b, g • C x b = C (g • x) b) ∧
      (∀ (u : Fˣ) x b, C (u • x) b = C x (fun j => (u : F) ^ evenDegree m j * b j)) ∧
      (∀ x b, Commute (C x b).val x.val) ∧
      ∀ x : Y, ∃ q : Y →L[F] (J → F), HasStrictFDerivAt χ q x ∧
        (∀ y j, q y j = (j.elim 1 (fun i => ((2*i.val + 1 + 1 : ℕ) : F))) *
          trace ((C x (Pi.single j 1)).val * y.val)) ∧
        (IsNilpotent x.val → x.val ^ (2*m) ≠ 0 → Function.Injective (C x) ∧
          (∀ᶠ w in 𝓝 x, ∀ z : Y, Commute z.val w.val ↔ z ∈ (C w).range) ∧
          ∃ D : Y →L[F] Y, (∀ z, (D z).val = x.val * z.val - z.val * x.val) ∧
            q.range = ⊤ ∧ q.ker = D.range)

end Langlands.Endoscopy.EvenOrthogonal
