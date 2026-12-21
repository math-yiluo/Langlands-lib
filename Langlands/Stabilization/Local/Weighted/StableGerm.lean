import Langlands.Stabilization.Local.Weighted.Germs

/-! # The ordinary Shalika germ on stable distributions -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w

namespace Langlands.Stabilization.Local.Weighted

variable (A : Tests.{u,v}) (s : A.Index → A.Index →₀ ℂ)

/-- A stable regular orbital evaluation in rational orbital coordinates.
The row contains the coefficients for the chosen orbital measures. -/
def stableRow (i : A.Index) : Dist A := Finsupp.linearCombination ℂ A.eval (s i)

/-- The kernel of the stable test quotient in invariant test coordinates. -/
def stableKernel : Submodule ℂ A.Q := ⨅ i, LinearMap.ker (stableRow A s i)

/-- Distributions factoring through the stable quotient. Intersect with a
geometric support subspace to obtain the stable geometric distributions. -/
def stableDual : Submodule ℂ (Dist A) := (stableKernel A s).dualAnnihilator

/-- Stable regular distributions obtained from rows indexed in `V`. -/
def stableSpan (V : Set A.Index) : Submodule ℂ (Dist A) :=
  Submodule.span ℂ (stableRow A s '' V)

variable {Y : Type w} [TopologicalSpace Y] (p : A.Index → Y) (C : Set Y)

/-- The stable neighborhood and cutoff property used in MW I.5.4 and II.2.2.
Each regular row is entirely inside or entirely outside the smaller neighborhood.
The test `f'` realizes multiplication by its characteristic function. -/
def StableCutoffs : Prop :=
  ∀ U ∈ 𝓝ˢ C, ∃ W ∈ 𝓝ˢ C, W ⊆ U ∧
    (∀ i, ∀ j ∈ (s i).support, p j ∈ W ↔ p i ∈ W) ∧
    ∀ f : A.Q, ∃ f' : A.Q, (∀ i, p i ∈ W → A.eval i f' = A.eval i f) ∧
      ∀ i, p i ∉ W → A.eval i f' = 0

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.StableCutoffs
