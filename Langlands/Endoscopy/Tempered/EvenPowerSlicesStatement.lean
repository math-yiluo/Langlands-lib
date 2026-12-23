import Langlands.Endoscopy.Tempered.EvenPowerFrameStatement
import Langlands.Endoscopy.Tempered.AdjointSlicesStatement

/-! # Regular slices for the even special orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal
open _root_.Matrix Generic Tempered MeasureTheory HarmonicAnalysis NormedSpace
open scoped _root_.Topology Matrix.Norms.Elementwise

universe i o k

/-- The trace and Pfaffian frame yields regular slices for an orbit row
covering one invariant fiber, with compatible masses and incident weights. -/
def EvenPowerSlicesStatement : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F] (m : ℕ) (d : Fˣ),
    let Y := lieSpace m d
    let G := evenPoints m d
    let J := Option (Fin m)
    letI := evenAdjoint m d
    letI : IsModuleTopology F Y := isModuleTopologyOfFiniteDimensional
    let χ := evenInvariant (m := m) (d := d)
    ∃ C : Y → (J → F) →L[F] Y,
      (∀ x : Y, ∃ q : Y →L[F] (J → F), HasStrictFDerivAt χ q x ∧
        ∀ y j, q y j = (j.elim 1 (fun i => ((2*i.val + 1 + 1 : ℕ) : F))) *
          trace ((C x (Pi.single j 1)).val * y.val)) ∧
      (∀ x : Y, IsNilpotent x.val → x.val ^ (2*m) ≠ 0 → Function.Injective (C x) ∧
        ∀ z : Y, Commute z.val x.val ↔ z ∈ (C x).range) ∧
      ∀ [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
        [MeasurableSpace (J → F)] [BorelSpace (J → F)] (db : Measure (J → F)) [db.IsAddHaarMeasure]
        (e : OpenPartialHomeomorph Y G) (s : Fˣ) {I : Type i} {O : Type o}
        (A : OrbitRow μ Y) (D : CharacterGerm.{i,0,o,k} I Y O) (N : O → OrbitTerm μ Y)
        (Δ c : O → ℂ) (a : Fin A.count → ℂ) (b : J → F),
        let X := fun j => (A.term j).x
        let x := fun r => (N r).x
        0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = exp z.val) →
        (∀ r, IsNilpotent (x r).val ∧ (x r).val ^ (2*m) ≠ 0) →
        (∀ r, D.regular r = (N r).integral) →
        (∀ r t, ∀ g : G, g • x r = x t → r = t) →
        (∀ j l, ∀ g : G, g • X j = X l → j = l) →
        ‖(s : F)‖ < 1 → D.dim = 2*m*(m+1) → 0 < A.count →
        (∀ j, χ (X j) = b) → (∀ y, χ y = b → ∃ j, ∃ g : G, g⁻¹ • X j = y) →
        (∀ r, c r ≠ 0 ∧ (N r).FrameMass e (C (x r)) db (c r)) →
        (∀ j, (A.term j).FrameMass e (C (X j)) db (a j)) →
        (∀ r j, x r ∈ closure (Set.range (fun p : ℕ × G => (s ^ 2) ^ p.1 • (p.2⁻¹ • X j))) →
          (A.term j).weight = Δ r * (a j / c r)) → A.RegularSlices D s Δ

end Langlands.Endoscopy.EvenOrthogonal
