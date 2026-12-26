import Langlands.Stabilization.Local.FiniteEpsilon
import Langlands.Stabilization.Local.EpsilonBound
import Langlands.Representation.Category.Basic

/-! # Finite-place traces of the epsilon tensor in X.7.3 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.FiniteTraceBound

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted PadicTraceBound FiniteEpsilon
open Langlands.Stabilization.Local.Spectral
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)}

variable (S : Family R V)

abbrev Reps := ∀ i : ↥V, Unitary.{u} (S.A i).levi.X
abbrev Heights := ∀ i : ↥V, HeightImage (S.A i).levi.X.α
abbrev Parameters := ∀ i : ↥V, RealTorus (HeightImage (S.A i).levi.X.α)

/-- A single Fourier summand on the tensor of almost compact orbital classes. -/
def term (π : Reps.{u} S) (s : Parameters S) (x : Heights S) : S.Target →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (↥V) ℂ).compLinearMap fun i =>
    phase (x i) (s i) • ((π i).trace.comp ((sourceChart (S.A i).levi.X).component (x i))))

variable {S}

def constantValue (f : S.Test) (π : Reps.{u} S) (s : Parameters S) : ℂ :=
  ∏ i, (π i).almost (S.compact i (f i)) (s i)

def epsilonValue (f : S.Test) (π : Reps.{u} S) (s : Parameters S) : ℂ :=
  ∑ i, (π i).almost (Twisted.epsilon (S.C i) (S.B i) (f i)) (s i) *
    ∏ j ∈ Finset.univ.erase i, (π j).almost (S.compact j (f j)) (s j)

def Conditions (f : S.Test) (Ω : ∀ i, Set (Unitary.{u} (S.A i).levi.X)) : Prop :=
  ∀ i, (∀ π ∈ Ω i, Representation.IsIrreducible π.ρ) ∧
    let q := Twisted.epsilon (S.C i) (S.B i) (f i)
    EpsilonBound.Cuspidal q ∧
    ∃ (A : TwistedSplitComponent (S.A i).levi.X.α) (U : Set (rationalPoints A.A.toGrp →* Circle))
      (P : Set (Unitary.{u} (S.A i).levi.X)), EpsilonBound.Reduction S.laws A U (Ω i) P ∧
        Schwartz.IsSchwartzClass (sourceChart (S.A i).levi.X) (Unitary.trace '' P) q

/-- Uniformity over irreducible representations for the compact factor, then
absolute convergence and simultaneous bounds for the two finite tensors. -/
def Statement : Prop :=
  PadicTraceBound.Statement.{u} → EpsilonBound.Statement.{u} →
  (∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k] {X Y : SourceSpace k}
    {t : LocalTriplet X} {L : SourceLevi X Y} (_C : ComparisonInputs t L)
    {Z : Type} [TopologicalSpace Z] (B : Twisted.Coordinates X Z)
    (laws : DescentLaws.{0}) (f : Twisted.tests t B.P.value),
    ∃ c : ℝ, 0 ≤ c ∧ ∀ π : Unitary.{u} Y, Representation.IsIrreducible π.ρ →
      ∀ s, ‖π.almost ((sourceChart Y).ofCompact (L.constant laws f.val)) s‖ ≤ c) ∧
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} (S : Family R V)
    (f : S.Test) (Ω : ∀ i, Set (Unitary.{u} (S.A i).levi.X)), Conditions f Ω →
    ∃ c : ℝ, 0 ≤ c ∧ ∀ π : Reps.{u} S, (∀ i, π i ∈ Ω i) → ∀ s : Parameters S,
      HasSum (fun x => term S π s x (S.constants (PiTensorProduct.tprod ℂ f)))
        (constantValue f π s) ∧
      HasSum (fun x => term S π s x (S.total (PiTensorProduct.tprod ℂ f)))
        (epsilonValue f π s) ∧
      ‖constantValue f π s‖ ≤ c ∧ ‖epsilonValue f π s‖ ≤ c

end Langlands.Stabilization.Local.FiniteTraceBound
