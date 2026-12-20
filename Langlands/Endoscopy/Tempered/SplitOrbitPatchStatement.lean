import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement
import Langlands.Endoscopy.Tempered.OrbitCellStatement
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Haar measures and small patches of split regular orbits -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Topology NNReal
open Filter MeasureTheory NormedSpace MulAction Tempered HarmonicAnalysis QuotientIntegration
  ActionOrbital

/-- An additive Haar measure determines group and stabilizer normalizations
for which a principal orbit has square homogeneity and normalized small patches. -/
def SplitOrbitPatchStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : Family) (n : ℕ) (c : Fin n → F),
    (∀ i, c i ≠ 0) →
    let G := points b n F
    letI := adjointAction b n F
    ∀ Y : lieSpace b n F, Y.val = ∑ i : Fin n, c i • negativeSimple b F i →
    let H := stabilizer G Y
    ∀ [IsModuleTopology F (lieSpace b n F)] [MeasurableSpace (lieSpace b n F)]
      [BorelSpace (lieSpace b n F)] [MeasurableSpace G] [BorelSpace G]
      [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (dY : AdditiveHaarMeasure (lieSpace b n F))
      (e : OpenPartialHomeomorph (lieSpace b n F) G)
      (L B : AddSubgroup (lieSpace b n F)) (d : Module.End F (lieSpace b n F)),
      0 ∈ e.source → e 0 = 1 → (∀ m ∈ e.source, (e m).val.val = exp m.val) →
      IsOpen (L : Set (lieSpace b n F)) → IsCompact (L : Set (lieSpace b n F)) →
      IsOpen (B : Set (lieSpace b n F)) → IsCompact (B : Set (lieSpace b n F)) →
      (∀ m, (d m).val = Y.val * m.val - m.val * Y.val) →
      (∀ s : Fˣ, ∀ m, d m ∈ scaledSubgroup B s ↔
        m ∈ scaledSubgroup L s ⊔ (LinearMap.ker d).toAddSubgroup) →
      Module.finrank F (lieSpace b n F) = n + 2 * n ^ 2 ∧
      ∃ (a : ℝ≥0) (_ : 0 < a) (_ : (a • μ).IsHaarMeasure) (_ : (a • μ).IsMulRightInvariant)
        (dh : Measure H) (_ : dh.IsHaarMeasure) (_ : dh.IsMulRightInvariant)
        (ν : Measure (LeftQuotient H)),
        IsCompatible H (a • μ) dh ν ∧
        (∃ V ∈ 𝓝 (0 : lieSpace b n F), V ⊆ e.source ∧
          ∀ U ⊆ V, IsOpen U → IsCompact U →
            (a • μ).real (e '' U) = dY.measure.real U ∧
            ∀ g : G, (a • μ).real ((fun x => g * e x * g⁻¹) '' U) = dY.measure.real U) ∧
        ∀ t : ℕ → Fˣ, Tendsto (fun j => (t j : F)) atTop (𝓝 0) →
        (∀ᶠ j in atTop,
          (dh.real {h : H | (h : G) ∈ e '' (scaledSubgroup L (t j) : Set (lieSpace b n F))} : ℂ) =
            dY.measure.real (L : Set (lieSpace b n F)) * dilationRadius (t j) ^ n) ∧
        ∀ D : Distribution (lieSpace b n F),
        (∀ φ : SchwartzBruhat (lieSpace b n F), D φ = orbitalIntegral G Y ν φ) →
          SquareHomogeneous F D (2 * n ^ 2) ∧
          OrbitPatch G Y D (2 * n ^ 2) (fun j => dilationRadius (t j))
            (fun j => {z | z - Y ∈ scaledSubgroup B (t j)})

end Langlands.Endoscopy.SplitBC
