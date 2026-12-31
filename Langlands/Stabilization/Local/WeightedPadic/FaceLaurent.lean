import Langlands.Stabilization.Local.WeightedPadic.BlockRegularity
import Langlands.TraceFormula.Ordinary.WeightedCharacter.LeviWeights

/-! # Laurent variation of relative chamber traces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal TraceFormula.Ordinary.WeightedCharacter
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

/-- A single Laurent fraction represents a face trace throughout the regular set
of the block, for any test endomorphism polynomial in the phases. -/
def FaceLaurentStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M)
    N D S, C.IsWeightBlock τ N D S → ∀ Q ∈ faces R a,
    ∀ (A : Finset Λ) (T : Λ → D.H →L[ℂ] D.H),
    let f := fun s => faceWeight R a (fun P ℓ => weightedBlock
      (RegularWeight.chamber a (D.J s) (D.opp s) P ℓ) (∑ x ∈ A, phase x s • T x)) Q
    ContinuousOn f S ∧ ∃ p q : Λ →₀ ℂ, ∀ s ∈ S, laurent q (fun x => phase x s) ≠ 0 ∧
      f s = (laurent q (fun x => phase x s))⁻¹ * laurent p (fun x => phase x s)

#check FaceLaurentStatement

end Langlands.Stabilization.Local.WeightedPadic
