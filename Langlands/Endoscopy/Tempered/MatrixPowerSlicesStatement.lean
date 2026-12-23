import Langlands.Endoscopy.Tempered.TracePowerSlicesStatement
import Langlands.Analysis.UltrametricMatrixPower

/-! # Power frames for matrix groups over a local field extension -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix MeasureTheory HarmonicAnalysis NormedSpace Filter
open scoped _root_.Topology Matrix.Norms.Elementwise

universe i o k

/-- The explicit frame, its behavior near the given regular points and the
regular slices for every admissible orbit row of the given dimension. -/
def PowerSliceData {F E ι : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CompleteSpace F] [NontriviallyNormedField E]
    [NormedAlgebra F E] [FiniteDimensional F E] [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix ι ι E)ˣ) (Y : Submodule F (Matrix ι ι E)) [MulAction G Y]
    (P : Y → Prop) {n : ℕ} (t : E →ₗ[F] F) (u : Fin n → E) (k : Fin n → ℕ) (d : ℕ) : Prop :=
  letI : IsModuleTopology F Y := isModuleTopologyOfFiniteDimensional
  let χ := fun (w : Y) j => t (trace (u j • w.val ^ (k j + 1)))
  ∃ C : Y → (Fin n → F) →L[F] Y, Continuous C ∧
    (∀ w z, (C w z).val = ∑ j, z j • (u j • w.val ^ k j)) ∧
    (∀ x, P x → Function.Injective (C x) ∧
      ∀ᶠ w in 𝓝 x, ∀ z : Y, Commute z.val w.val ↔ z ∈ (C w).range) ∧
    ∀ [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
      [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
      (db : Measure (Fin n → F)) [db.IsAddHaarMeasure]
      (e : OpenPartialHomeomorph Y G) (s : Fˣ) {I : Type i} {O : Type o}
      (A : OrbitRow μ Y) (D : CharacterGerm.{i,0,o,k} I Y O) (N : O → OrbitTerm μ Y)
      (Δ c : O → ℂ) (a : Fin A.count → ℂ) (b : Fin n → F),
      let X := fun j => (A.term j).x
      let x := fun r => (N r).x
      0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = exp z.val) →
      (∀ r, P (x r)) → (∀ r, D.regular r = (N r).integral) →
      (∀ r l, ∀ g : G, g • x r = x l → r = l) →
      (∀ j l, ∀ g : G, g • X j = X l → j = l) →
      ‖(s : F)‖ < 1 → D.dim = d → 0 < A.count →
      (∀ j, χ (X j) = b) → (∀ y, χ y = b → ∃ j, ∃ g : G, g⁻¹ • X j = y) →
      (∀ r, c r ≠ 0 ∧ (N r).FrameMass e (C (x r)) db (c r)) →
      (∀ j, (A.term j).FrameMass e (C (X j)) db (a j)) →
      (∀ r j, x r ∈ closure (Set.range (fun p : ℕ × G => (s ^ 2) ^ p.1 • (p.2⁻¹ • X j))) →
        (A.term j).weight = Δ r * (a j / c r)) →
      Continuous χ ∧ (∀ (g : G) z, χ (g • z) = χ z) ∧ A.RegularSlices D s Δ

/-- Scalar multiples of powers that form a basis of each specified Lie
centralizer give the regular slice calculation over the ground field. -/
def MatrixPowerSlicesStatement : Prop :=
  ∀ {F E ι : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [CharZero F] [NontriviallyNormedField E] [IsUltrametricDist E]
    [NormedAlgebra F E] [FiniteDimensional F E] [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix ι ι E)ˣ) (Y : Submodule F (Matrix ι ι E))
    [MulAction G Y] [LocallyCompactSpace G] [ContinuousSMul G Y] [SMulCommClass G F Y]
    (P : Y → Prop) {n : ℕ} (t : E →ₗ[F] F) (u : Fin n → E) (k : Fin n → ℕ) (d : ℕ),
    let v := fun (w : Y) j => u j • w.val ^ k j
    (∀ (g : G) (w : Y), (g • w).val = g.val.val * w.val * (g.val⁻¹).val) →
    (∀ y : Y, (∀ z : Y, t (trace (y.val * z.val)) = 0) → y = 0) →
    (∀ w j, v w j ∈ Y) → (∀ w z : Y, w.val * z.val - z.val * w.val ∈ Y) →
    (∀ x, P x → LinearIndependent F (v x) ∧
      ∀ z : Y, Commute z.val x.val → z.val ∈ Submodule.span F (Set.range (v x))) →
    (∀ [MeasurableSpace G] [BorelSpace G] (x : Y), P x → ∀ s : Fˣ, ∃ g : G, g • x = s ^ 2 • x) →
    (∑ j, 2 * k j) = d → PowerSliceData.{i,o,k} G Y P t u k d

end Langlands.Endoscopy.Tempered
