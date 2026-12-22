import Langlands.Stabilization.Local.StableTheta
import Langlands.Stabilization.Local.Schwartz.Vanishing

/-! # Stable chamber vanishing, MW VIII.2.4 -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.StableSystem
open Endoscopy.SimultaneousTransfer CompactSystem GMFamily Spectral Chamber Schwartz

universe u v w r t k z

variable {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) {V : Type t} [AddCommGroup V] [Module ℂ V]
    {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : Submodule ℝ E} {Λ : AddSubgroup a}

/-- The ordinary input used at a smaller group in the chosen recursion. -/
def nextInput (G : ι) (s : S.Proper G) (x : (A G).Q) : (A (S.child G s)).Q :=
  S.lift (S.child G s) (S.transfer G s x)

/-- The common chamber and denominator data for the proper-Levi calculation.
Denominators may be enlarged to include those of all smaller terms. -/
structure ChamberData (a : Submodule ℝ E) (Λ : AddSubgroup a) where
  roots : ι → Finset E
  symmetric : ∀ G r, r ∈ roots G → -r ∈ roots G
  subset : ∀ G s, roots (S.child G s) ⊆ roots G
  weight : ∀ G, parabolics (roots G) a → a → ℝ
  partition : ∀ G, IsPartition (weight G)
  restrict : ∀ G s, weight (S.child G s) = restrictWeights (subset G s) (weight G)
  poles : ∀ G, (A G).Q → List (↥Λ × ℂ)
  rays : ∀ G x, OnCorootRays (fun r : roots G => restrictedRoot a r) (poles G x)
  sublist : ∀ G s x, (poles (S.child G s) (S.nextInput G s x)).Sublist (poles G x)

variable {S}

/-- Rationality with the specified poles and vanishing on every deep contour. -/
def ChamberData.Vanishes (D : S.ChamberData a Λ) (σ : Measure (RealTorus Λ))
    (tr : V →ₗ[ℂ] (Torus Λ → ℂ)) (F : Row A V) : Prop :=
  ∀ G x, HasPolesIn (D.poles G x) (tr (F G x)) ∧
    ∀ w ν : parabolics (D.roots G) a → (a →ₗ[ℝ] ℝ), IsDeep w ν (D.poles G x) →
      chamberCoefficient σ (D.weight G) ν (tr (F G x)) = 0

/-- Pass the ordinary vanishing property to the stable subtraction for a fixed
stable elliptic test, using the analytic vanishing step of VIII.1.8. -/
def StableVanishingStatement : Prop :=
  VanishingStepStatement.{z,r} →
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) {V : Type t} [AddCommGroup V] [Module ℂ V]
    {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : Submodule ℝ E} {Λ : AddSubgroup a}, FullLattice Λ →
  ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (D : S.ChamberData a Λ) (tr : V →ₗ[ℂ] (Torus Λ → ℂ)) (base : Row A V),
    D.Vanishes σ tr base → D.Vanishes σ tr (S.subtract base)

end Langlands.Stabilization.Local.StableSystem
