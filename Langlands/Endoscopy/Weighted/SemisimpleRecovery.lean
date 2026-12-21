import Langlands.Endoscopy.SimultaneousTransfer.OrbitRestriction
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Recovering a fixed semisimple element on a moving slice -/

noncomputable section
open Filter Topology Langlands.QuotientIntegration Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w z

/-- The map recovers the fixed element on nearby commuting inputs. Equivariance
then recovers its conjugate even for conjugators leaving every compact set. -/
def FixedSelectorStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (A : Type v) [Ring A] [Nontrivial A]
    [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A] [IsModuleTopology F A]
    (S Y : A), (Algebra.lmul F A S).IsSemisimple → Commute S Y → IsNilpotent (Y - S) →
    ∃ r : A → A, Continuous r ∧
      (∀ (g : Aˣ) x, r (↑g⁻¹ * x * ↑g) = ↑g⁻¹ * r x * ↑g) ∧
      ∀ᶠ x in 𝓝 Y, Commute S x → r x = S

/-- One compact set in the quotient by the stabilizer of the fixed element
suffices for all nearby points in the commuting slice. -/
def CentralizerBoundStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (A : Type v) [Ring A] [Nontrivial A]
    [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A] [IsModuleTopology F A]
    {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Type z} [TopologicalSpace X] (B : TwistedSpace G X) (s p : X)
    {H : Subgroup G} (h : H ≤ B.centralizer s) (i : X → A) (ρ : G →* Aˣ),
    IsProperMap (cosetOrbit B s h) → IsProperMap i →
    (∀ g x, i (B.conj g x) = ↑(ρ g)⁻¹ * i x * ↑(ρ g)) →
    (Algebra.lmul F A (i s)).IsSemisimple → Commute (i s) (i p) → IsNilpotent (i p - i s) →
    ∀ K : Set X, IsCompact K → ∃ T : Set (LeftQuotient H), IsCompact T ∧
      ∀ᶠ x in 𝓝 p, Commute (i s) (i x) → ∀ g, B.conj g x ∈ K → leftQuotientMap H g ∈ T

def SemisimpleRecoveryStatement : Prop :=
  FixedSelectorStatement.{u,v} ∧ CentralizerBoundStatement.{u,v,w,z}

end Langlands.Endoscopy.Weighted.Unramified
