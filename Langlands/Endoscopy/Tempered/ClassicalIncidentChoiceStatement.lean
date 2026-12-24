import Langlands.Endoscopy.Tempered.ClassicalSeparableSlicesStatement
import Langlands.Endoscopy.Tempered.IncidentChoiceStatement

/-! # The incident semisimple orbit for each regular nilpotent in two classical families -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix Generic MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  Weighted Module NormedSpace
open scoped NNReal _root_.Topology Matrix.Norms.Elementwise

universe i o k

/-- Separable orbital rows, with a single index map that works for all choices
of the weights after fixing the Haar measures and the nilpotent terms. -/
def MatrixIncidentData {F E ι J : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CompleteSpace F] [NontriviallyNormedField E]
    [NormedAlgebra F E] [FiniteDimensional F E] [Fintype ι] [DecidableEq ι] [Fintype J]
    (G : Subgroup (Matrix ι ι E)ˣ) (Y : Submodule F (Matrix ι ι E)) [MulAction G Y]
    (P : Y → Prop) (β₀ : LinearMap.BilinForm F Y) (χ : Y → J → F) (dim : ℕ) : Prop :=
  letI : IsModuleTopology F Y := isModuleTopologyOfFiniteDimensional
  Continuous χ ∧ (∀ (g : G) y, χ (g • y) = χ y) ∧
  ∃ (d : Y → Y →ₗ[F] Y) (C : Y → (J → F) →L[F] Y),
    (∀ y z, (d y z).val = y.val * z.val - z.val * y.val) ∧
    (∀ x, P x → Function.Injective (C x) ∧ ∀ z : Y, Commute z.val x.val ↔ z ∈ (C x).range) ∧
    ∀ [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
      [MeasurableSpace Y] [BorelSpace Y] (e : OpenPartialHomeomorph Y G)
      (ψ : UnitaryAdditiveCharacter F) (c : Fˣ) (A : OrbitRow μ Y),
      let β := (c : F) • β₀
      let X := fun j => (A.term j).x
      0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = exp z.val) →
      (∀ j, ∃ p : Polynomial F, p.Separable ∧ Polynomial.aeval (X j).val p = 0) →
      (∀ j, detModuloKernel (d (X j)) ≠ 0) ∧
      ∃ a : Fin A.count → ℝ≥0,
        (∀ j, a j ≠ 0 ∧ (A.term j).SelfDualMass ψ β e (d (X j)) (a j : ℂ)) ∧
        ∀ [MeasurableSpace (J → F)] [BorelSpace (J → F)] (db : Measure (J → F))
          [db.IsAddHaarMeasure] (dy : Measure Y) (s : Fˣ) {I : Type i} {O : Type o}
          (D : CharacterGerm.{i,0,o,k} I Y O) (N : O → OrbitTerm μ Y)
          (b : J → F),
          let x := fun r => (N r).x
          let u := fun j => (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
            (detModuloKernel (d (X j)))) : ℂ) * (a j : ℂ)
          let incident := fun r j => x r ∈ closure (Set.range
            (fun p : ℕ × G => (s ^ 2) ^ p.1 • (p.2⁻¹ • X j)))
          dy = pairingSelfDualMeasure ψ β → (∀ r, P (x r)) →
          (∀ r, D.regular r = (N r).integral) →
          (∀ r l, ∀ g : G, g • x r = x l → r = l) → (∀ j l, ∀ g : G, g • X j = X l → j = l) →
          ‖(s : F)‖ < 1 → D.dim = dim → 0 < A.count →
          (∀ j, χ (X j) = b) → (∀ y, χ y = b → ∃ j, ∃ g : G, g⁻¹ • X j = y) →
          (∀ r, ∃ L : AddSubgroup Y, IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
            (∀ y, (∀ z ∈ L, ψ.complex (β z (d (x r) y)) = 1) ↔
              y ∈ L ⊔ (LinearMap.ker (d (x r))).toAddSubgroup) ∧
            let q := (dy.real (L : Set Y) : ℂ) / (db.real ((C (x r)) ⁻¹' (L : Set Y)) : ℂ)
            q ≠ 0 ∧ (N r).FrameMass e (C (x r)) db q) →
          ∃ R : O → Fin A.count,
            (∀ r j, incident r j ↔ j = R r) ∧ (∀ r, u (R r) ≠ 0) ∧
            (∀ w, (A.withWeights w).RegularSlices D s (fun r => w (R r) / u (R r))) ∧
            (∀ (r : O) (w : Fin A.count → ℂ), (∃ j, incident r j ∧ w j = u j) →
              w (R r) / u (R r) = 1) ∧
            ∀ t : Fin A.count → ℂ,
              (A.withWeights (fun j => u j * t j)).RegularSlices D s (fun r => t (R r))

/-- Incidence and regular coefficients for even special orthogonal and unitary groups. -/
def ClassicalIncidentChoiceStatement : Prop :=
  (∀ (F : Type) [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F] (m : ℕ) (d : Fˣ),
    letI := evenAdjoint m d
    MatrixIncidentData.{i,o,k} (evenPoints m d) (EvenOrthogonal.lieSpace m d)
      (fun x => IsNilpotent x.val ∧ x.val ^ (2*m) ≠ 0) (EvenOrthogonal.lieTrace m d)
      (EvenOrthogonal.evenInvariant (m := m) (d := d)) (2*m*(m+1))) ∧
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := LocalGalois.localNormedField F
    letI := LocalGalois.localNormedField_complete F
    letI := LocalField.FiniteExtension.normedField F (TraceCartan.Extension a)
    letI := LocalField.FiniteExtension.normedAlgebra F (TraceCartan.Extension a)
    letI := unitaryAdjoint a (n+1)
    MatrixIncidentData.{i,o,k} (QuasiSplitUnitary.groupOf (UnitaryRegular.conjugation a) (n+1))
      (UnitaryRegular.lieSpace a (n+1)) (fun x => IsNilpotent x.val ∧ x.val ^ n ≠ 0)
      (UnitaryRegular.lieTrace a (n+1))
      (fun w (j : Fin (n+1)) => (2 : F)⁻¹ * Algebra.trace F (TraceCartan.Extension a)
        (trace (UnitaryRegular.unitaryPowerWeight a j.val • w.val ^ (j.val + 1)))) ((n+1)*n)

end Langlands.Endoscopy.Tempered
