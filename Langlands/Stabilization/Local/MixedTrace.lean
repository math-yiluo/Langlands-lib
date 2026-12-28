import Langlands.Stabilization.Local.FiniteTraceBound
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Mixed local insertions and absolute convergence in MW X.7.3 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical TensorProduct
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Spectral
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.MixedTrace

open AdelicInduction Weighted PadicTraceBound FiniteEpsilon FiniteTraceBound
open Langlands.Stabilization.Local.Spectral
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

universe u

/-- Continuous archimedean characters with rapid bounds in both the
local infinitesimal character and the common imaginary twist. -/
def Rapid {I A : Type} [NormedAddCommGroup A] (m : I → ℝ) (a : I → A → ℂ) : Prop :=
  (∀ i, Continuous (a i)) ∧ ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ i p, (1 + |m i| + ‖p‖)^N * ‖a i p‖ ≤ C

/-- Put epsilon at exactly one place and a constant term at every other
place, summing first over the finite places and then over the infinite ones. -/
def row {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {H : AdelicTwist F M} {R : ProperLeviMap D H}
    {V : Finset (FinitePlace F)} {S : Family R V}
    (f : S.Test) {I A : Type} (π : I → Reps.{u} S) (s : A → Parameters S)
    (a b : NumberField.InfinitePlace F → I → A → ℂ) (i : I) (p : A) : ℂ :=
  epsilonValue f (π i) (s p) * (∏ v, a v i p) +
    constantValue f (π i) (s p) *
      ∑ v : NumberField.InfinitePlace F, ∏ w, if w = v then b w i p else a w i p

/-- Estimate (4) for the mixed tensor. With the counting input (3) this
gives absolute convergence and summable bounds for all frequency moments. -/
def Statement : Prop :=
  PadicTraceBound.Statement.{u} → EpsilonBound.Statement.{u} → FiniteTraceBound.Statement.{u} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {H : AdelicTwist F M} {R : ProperLeviMap D H}
    {V : Finset (FinitePlace F)} (S : Family R V)
    (f : S.Test) (Ω : ∀ v, Set (Unitary.{u} (S.A v).levi.X)), Conditions f Ω →
    ∀ {I A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
      [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
      (π : I → Reps.{u} S), (∀ i v, π i v ∈ Ω v) →
      ∀ s : A → Parameters S, (∀ v x, Continuous (fun p => phase x (s p v))) →
      ∀ (m : NumberField.InfinitePlace F → I → ℝ)
        (a b : NumberField.InfinitePlace F → I → A → ℂ),
        (∀ v, Rapid (m v) (a v)) → (∀ v, Rapid (m v) (b v)) →
        let r := fun i => ∑ v, |m v i|
        let t := row f π s a b
        (∀ i, Continuous (t i)) ∧
        (∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i p, (1 + r i + ‖p‖)^N * ‖t i p‖ ≤ C) ∧
        ∀ (z : I → ℂ) (k : ℕ), Summable (fun i => ‖z i‖ / (1 + r i)^k) →
          let g := fun i p => z i * t i p
          (∀ i, Integrable (g i)) ∧ (∀ p, Summable (fun i => ‖g i p‖)) ∧
          Summable (fun i => ∫ p, ‖g i p‖) ∧
          ∀ N : ℕ, (∃ w : I → ℝ, Summable w ∧ ∀ i p, (1 + ‖p‖)^N * ‖g i p‖ ≤ w i) ∧
            Summable (fun i => ∫ p, (1 + ‖p‖)^N * ‖g i p‖)

#check Rapid
#check row
#check Statement

end Langlands.Stabilization.Local.MixedTrace
