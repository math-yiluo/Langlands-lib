import Mathlib.FieldTheory.Separable
import Langlands.Endoscopy.Generic.SignedOrbitModulus
import Langlands.Endoscopy.Tempered.SelfDualFrameStatement
import Langlands.Endoscopy.Tempered.DiscriminantMassStatement

/-! # Separable orbital masses in power coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered Weighted MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation NormedSpace
open scoped _root_.Topology
universe h

set_option maxHeartbeats 800000 in
/-- For a separable matrix with a power frame the centralizer has a positive
self-dual mass. Comparing its coordinate mass with a matching lattice at an
incident orbit gives this self-dual mass times the square root discriminant. -/
def SeparablePowerMassStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    [FiniteDimensional F E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [MulAction H T] [ContinuousSMul H T]
    (ν : Measure H) [ν.IsHaarMeasure] {n : ℕ} (ι : H →* GeneralLinear n E)
    (i : T →ₗ[F] Matrix (Fin n) (Fin n) E) (e : OpenPartialHomeomorph T H)
    (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F T) (d : T → T →ₗ[F] T)
    {m : ℕ} (u : Fin m → E) (k : Fin m → ℕ) (C : T → (Fin m → F) →L[F] T),
    Topology.IsEmbedding i → (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) →
    0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (ι (e y)).val = exp (i y)) →
    β.Nondegenerate → (∀ y z, β y z = signedTraceForm F E n (i y) (i z)) →
    (∀ y z, i (d y z) = i y * i z - i z * i y) → Continuous C →
    (∀ y b, i (C y b) = ∑ j, b j • (u j • i y ^ k j)) →
    ∀ M : OrbitTerm ν T,
      let X := M.x
      let framed := fun y => Function.Injective (C y) ∧
        ∀ w, Commute (i w) (i y) ↔ w ∈ (C y).range
      (i X).charpoly.Separable → framed X →
      detModuloKernel (d X) ≠ 0 ∧ (∃ v : ℝ, 0 < v ∧ M.SelfDualMass ψ β e (d X) (v : ℂ)) ∧
      ∀ [MeasurableSpace (Fin m → F)] [BorelSpace (Fin m → F)]
        (db : Measure (Fin m → F)) [db.IsAddHaarMeasure] (v a : ℂ),
        M.SelfDualMass ψ β e (d X) v → M.FrameMass e (C X) db a →
        ∀ (s : Fˣ) (x : T) (L : AddSubgroup T),
          x ∈ closure (Set.range (fun p : ℕ × H => (s ^ 2) ^ p.1 • (p.2⁻¹ • X))) →
          (∀ᶠ y in 𝓝 x, framed y) → signedOrbitDimension i x = ∑ j, 2 * k j →
          IsOpen (L : Set T) → IsCompact (L : Set T) →
          (∀ y, (∀ z ∈ L, ψ.complex (β z (d x y)) = 1) ↔
            y ∈ L ⊔ (LinearMap.ker (d x)).toAddSubgroup) →
          let q := ((pairingSelfDualMeasure ψ β).real (L : Set T) : ℂ) /
            (db.real (C x ⁻¹' (L : Set T)) : ℂ)
          q ≠ 0 ∧ a / q = v * (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
            (detModuloKernel (d X))) : ℂ)

end Langlands.Endoscopy.Generic
