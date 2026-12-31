import Langlands.Stabilization.Local.WeightedReal.KRealExtension
import Langlands.Stabilization.Local.WeightedReal.RealFullRegular

/-! # The full-Levi invariant integral on a real K-space -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open SimultaneousTransfer Transfer.Archimedean GeometricTransfer KOrbital
open scoped CategoryTheory.MonObj TensorProduct Manifold ContDiff
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Local.WeightedReal

/-- All geometric semisimple classes, indexed by their points to avoid choosing representatives. -/
def kFullClasses (K : MW.KSpace) (s : {x : K.points // K.Semisimple x}) : Set K.points :=
  geometricSemisimpleClass K s.val

theorem mem_kFullClasses {K : MW.KSpace} (s : {x : K.points // K.Semisimple x}) (t : K.points) :
    t ∈ kFullClasses K s ↔ K.Semisimple t ∧ K.Conjugate s.val t := Iff.rfl

variable {K : MW.KSpace} (C : KOrbital.Data K)

/-- The span of the geometric fibres, all of which are equisingular for the full Levi. -/
abbrev kFullGeom := kGeomFamily C (kFullClasses K)

/-- The full-Levi invariant integral, with the measure and dual measure contracted. -/
def kFullInvariant := KOrbital.pairing C (D := ↥(kFullGeom C)) (V := KOrbital.I C)
  ((invariant C).pairMap (kFullGeom C))

/-- The full-Levi pairing is locally represented and determined among such functionals
by its values on single strongly regular generators with one normalized dual measure.
Both elementwise weighted limits realize this pairing with the transported Haar measure. -/
def KRealFullStatement : Prop :=
  ∀ (K : MW.KSpace) (C : KOrbital.Data K),
    kRegularCover C (kFullClasses K) Set.univ ∧
    kRegularSpan C Set.univ ≤ kFullGeom C ∧
    (∀ f : KOrbital.I C ⊗[ℂ] Mes C,
      kRepresents C (kFullClasses K) (kRegularValues C f) ((kFullInvariant C).flip f) ∧
      ∀ (v : (Σ i, Regular (K.θ i)) → ℂ) (F : Module.Dual ℂ (kFullGeom C ⊗[ℂ] DualMes C)),
        kRepresents C (kFullClasses K) v F →
        (F = (kFullInvariant C).flip f ↔
          ∀ (p : Σ i, Regular (K.θ i)) (d : kFullGeom C),
            d.val.toLinearMap = (invariant C).tests.eval p →
            F (d ⊗ₜ[ℂ] (coord C).toLinearMap) = kRegularValues C f p)) ∧
    ∀ (i : K.family.Index) (p : Regular (K.θ i)),
      letI := (C i).affine
      letI := (C i).affineHom
      letI := (C i).finiteType
      letI := (C i).norm
      letI := (C i).normedSpace
      letI := (C i).charts
      let D := (C i).D
      let N := (C i).M
      ∃ d : kFullGeom C, d.val.toLinearMap = (invariant C).tests.eval ⟨i, p⟩ ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (R : Finset E)
        (X : RealJData (fullLeviChart D) R (centralSpace R)),
        ∃ (h : (fullLeviChart D).stabilizer (X.C p.val) = neutralPoints (N.model p).i)
          (dh : Measure (X.neutral p.val)) (hdh : dh.IsHaarMeasure),
          letI := hdh
          dh.map (X.measures p.val).e =
            (h.symm ▸ N.measure p : OrbitMeasure D.dg ((fullLeviChart D).stabilizer (X.C p.val))).dh ∧
          ∀ (m : DualMes C) (f : ∀ j, (C j).orbital.tests.Test) (n : Mes C),
            let z := kFullInvariant C (d ⊗ₜ[ℂ] m) ((invariant C).proj f ⊗ₜ[ℂ] n)
            z = m n * weightedJ (V := (C i).V) X D.ω p.val D.dg dh (f i) ∧
            z = m n * arthurJ (V := (C i).V) X D.ω p.val D.dg dh (f i)

#check KRealFullStatement

end Langlands.Stabilization.Local.WeightedReal
