import Langlands.Endoscopy.Generic.SliceDifferential
import Mathlib.Analysis.Normed.Module.Basic

/-! # Twisted slices in Cayley coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Filter
open scoped _root_.Topology

universe g h

/-- Cayley equations and the linear actions of the twist and conjugation
suffice to compute both strict derivatives and their relative volume. -/
def CayleySliceStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F]
    {M T : Type} [NormedAddCommGroup M] [NormedSpace F M] [ProperSpace M]
    [NormedAddCommGroup T] [NormedSpace F T] [ProperSpace T]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace T] [BorelSpace T]
    {A : Type} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (θ : MulAut G) (ι : H →* G) (m : H) (e : OpenPartialHomeomorph (M × T) G)
    (b : OpenPartialHomeomorph T H) (C : M ≃L[F] M) (L : T →L[F] T)
    (ρ : G →* A) (i : M × T →L[F] A) (σ : A →+ A),
    Function.Injective ι → Function.Injective ρ → ChartAddition F e → ChartAddition F b →
    (∀ᶠ v in 𝓝 (0 : M × T), ρ (e v) * (1 - i v) = 1 + i v) →
    (∀ᶠ y in 𝓝 (0 : T), ρ (ι (b y)) * (1 - i (0,y)) = 1 + i (0,y)) →
    σ 1 = 1 → (∀ a d, σ (a * d) = σ d * σ a) →
    (∀ g, σ (ρ g) = ρ ((θ g)⁻¹)) → (∀ x, σ (i (x,0)) = i (x,0)) →
    (∀ x, ρ ((ι m)⁻¹) * i (x,0) * ρ (ι m) = i (C x - x,0)) →
    (∀ z, ρ ((ι m)⁻¹) * i (0,z) * ρ (ι m) = i (0,L z)) →
    let c := fun p : M × T => (e (p.1,0), m * b p.2)
    ∃ P Q : ((M × T) × T) ≃L[F] ((M × T) × T),
      LeftDerivative (e.prod b) (sliceSource ι c b) P ∧
      LeftDerivative (e.prod b) (sliceTarget θ ι c b) Q ∧
      (addEquivAddHaarChar C.toContinuousAddEquiv : ℝ) *
        (addEquivAddHaarChar P.toContinuousAddEquiv : ℝ) =
        (addEquivAddHaarChar Q.toContinuousAddEquiv : ℝ)

end Langlands.Endoscopy.Generic
