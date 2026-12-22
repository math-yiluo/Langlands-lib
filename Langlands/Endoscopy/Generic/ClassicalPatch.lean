import Langlands.Endoscopy.Generic.AdjointChart
import Langlands.Endoscopy.Generic.QuotientOrbits
import Langlands.Endoscopy.Tempered.FrameMassStatement
import Langlands.Endoscopy.Tempered.OrbitCellStatement

/-! # A common chart normalization for classical regular nilpotent orbital integrals -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Generic
open MeasureTheory Tempered HarmonicAnalysis Tempered.TraceCartan QuasiSplitUnitary

/-- Normalize group Haar measure once for the whole chart. At every
nilpotent with nonvanishing `k`-th power, normalize the orbital distribution
for the chosen lattice and coordinates on the centralizer. -/
def MatrixOrbitPatch {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : Type} [Ring A] [Algebra F A]
    [TopologicalSpace A] [IsTopologicalRing A] (G : Subgroup Aˣ) (Y : Submodule F A)
    [MulAction G Y] (k dim : ℕ) : Prop :=
  ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [MeasurableSpace Y] [BorelSpace Y] (dY : Measure Y) [dY.IsAddHaarMeasure]
    (e : OpenPartialHomeomorph Y G), 0 ∈ e.source → e 0 = 1 →
    (∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val) →
    ∃ c : ℝ≥0, 0 < c ∧ (c • μ).IsHaarMeasure ∧
      (∃ U ∈ 𝓝 (0 : Y), ∀ V ⊆ U, IsOpen V → IsCompact V →
        ∀ g : G, (c • μ).real ((fun z => g * e z * g⁻¹) '' V) = dY.real V) ∧
      ∀ x : Y, IsNilpotent x.val → x.val ^ k ≠ 0 →
      ∃ D : Y →ₗ[F] Y, (∀ z, (D z).val = x.val * z.val - z.val * x.val) ∧
        Module.finrank F (LinearMap.range D) = dim ∧
        ∀ (L : AddSubgroup Y) (R : Distribution Y) {J : Type} [Fintype J]
          [MeasurableSpace (J → F)] [BorelSpace (J → F)]
          (db : Measure (J → F)) [db.IsAddHaarMeasure] (C : (J → F) →L[F] Y) (w : ℂ),
        IsOpen (L : Set Y) → IsCompact (L : Set Y) → QuotientOrbital (c • μ) x R →
        Function.Injective C → (∀ z : Y, Commute z.val x.val ↔ z ∈ C.range) →
        let q := (dY.real (L : Set Y) : ℂ) / (db.real (C ⁻¹' (L : Set Y)) : ℂ)
        q ≠ 0 ∧ ∃ (r : ℝ≥0) (T : OrbitTerm (c • μ) Y), 0 < r ∧ T.x = x ∧ T.weight = w ∧
          T.integral = (r : ℂ) • R ∧ QuotientOrbital (c • μ) x T.integral ∧ T.FrameMass e C db q ∧
          ∀ (B : AddSubgroup Y) (t : ℕ → Fˣ), IsOpen (B : Set Y) → IsCompact (B : Set Y) →
          (∀ s : Fˣ, ∀ m, D m ∈ scaledSubgroup B s ↔
            m ∈ scaledSubgroup L s ⊔ (LinearMap.ker D).toAddSubgroup) →
          Filter.Tendsto (fun n => (t n : F)) Filter.atTop (𝓝 0) →
          OrbitPatch G x T.integral dim (fun n => dilationRadius (t n))
            (fun n => {z | z - x ∈ scaledSubgroup B (t n)})

/-- The common chart normalization for even orthogonal and unitary groups. -/
def ClassicalPatchStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    (∀ (m : ℕ) (d : Fˣ),
      letI := evenLinearAdjoint m d
      MatrixOrbitPatch (evenPoints m d) (EvenOrthogonal.lieSpace m d) (2*m) (2*m*(m+1))) ∧
    (∀ (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
      letI := LocalField.FiniteExtension.normedField F (Extension a)
      letI := unitaryLinearAdjoint a (n+1)
      MatrixOrbitPatch (groupOf (UnitaryRegular.conjugation a) (n+1))
        (UnitaryRegular.lieSpace a (n+1)) n ((n+1)*n))

end Langlands.Endoscopy.Generic
