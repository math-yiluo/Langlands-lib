import Langlands.Stabilization.Local.MixedTrace
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Height translates for mixed spectral rows in X.7.3 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical RealInnerProductSpace FourierTransform SchwartzMap
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Spectral
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.MixedInversion

open AdelicInduction Weighted PadicTraceBound FiniteEpsilon FiniteTraceBound MixedTrace
open Langlands.Stabilization.Local.Spectral
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

universe u

/-- The phases are written with the sign of the inverse Fourier kernel.
The height vector can incorporate the sign of the local twist. -/
def Statement : Prop :=
  (∀ {A J : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
      [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
      (c : J → ℂ) (y : J → A) (w : 𝓢(A, ℂ)), Summable c →
    let g := fun p => (∑' j, c j * (𝐞 ⟪p, y j⟫ : ℂ)) * w p
    Integrable g ∧ Integrable (𝓕⁻ g) ∧
    ∀ X, HasSum (fun j => c j * (𝓕⁻ w) (X + y j)) (𝓕⁻ g X)) ∧
  (PadicTraceBound.Statement.{u} → EpsilonBound.Statement.{u} → FiniteTraceBound.Statement.{u} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {H : AdelicTwist F M} {R : ProperLeviMap D H}
    {V : Finset (FinitePlace F)} (S : Family R V)
    (f : S.Test) (Ω : ∀ v, Set (Unitary.{u} (S.A v).levi.X)), Conditions f Ω →
    ∀ {I A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
      [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
      (π : I → Reps.{u} S), (∀ i v, π i v ∈ Ω v) →
      ∀ s : A → Parameters S,
      (∀ v x, ∃ y : A, ∀ p, phase x (s p v) = (𝐞 ⟪p, y⟫ : ℂ)) →
      ∀ (a b : NumberField.InfinitePlace F → I → 𝓢(A, ℂ)) (z : I → ℂ) (i : I),
        let g := fun p => z i * row f π s (fun v j => a v j) (fun v j => b v j) i p
        Integrable g ∧ Integrable (𝓕⁻ g))

#check Statement

end Langlands.Stabilization.Local.MixedInversion
