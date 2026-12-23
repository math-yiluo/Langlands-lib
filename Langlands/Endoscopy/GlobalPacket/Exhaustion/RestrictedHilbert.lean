import Langlands.Representation.Archimedean.SmoothVectors
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Hilbert restricted products of local packet representations -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean
open scoped InnerProductSpace Topology Classical

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe w

/-- Local actions pulled back to a common group, with unit vectors fixed
outside a locally uniform finite set of places. -/
structure UnitaryFactors (A I : Type) [Group A] [TopologicalSpace A] where
  H : I → Type w
  [norm : ∀ i, NormedAddCommGroup (H i)]
  [inner : ∀ i, InnerProductSpace ℂ (H i)]
  [complete : ∀ i, CompleteSpace (H i)]
  π : ∀ i, A →* (H i →L[ℂ] H i)
  continuous : ∀ i, IsContinuousRepresentation (π i)
  isometric : ∀ i g x, ‖π i g x‖ = ‖x‖
  unit : ∀ i, H i
  normalized : ∀ i, ‖unit i‖ = 1
  fixed : ∀ g : A, ∃ S : Finset I, ∀ᶠ h in 𝓝 g, ∀ i ∉ S, π i h (unit i) = unit i

attribute [instance] UnitaryFactors.norm UnitaryFactors.inner UnitaryFactors.complete

namespace UnitaryFactors
variable {A I : Type} [Group A] [TopologicalSpace A] (P : UnitaryFactors.{w} A I)

/-- Elementary tensors are indexed by families equal to the chosen unit vectors
at all but finitely many places. -/
abbrev Family := {x : ∀ i, P.H i // ∃ S : Finset I, ∀ i ∉ S, x i = P.unit i}

/-- The restricted tensor action before taking linear combinations. -/
def move (g : A) (x : P.Family) : P.Family := by
  refine ⟨fun i => P.π i g (x.val i), ?_⟩
  obtain ⟨S, hs⟩ := x.property
  obtain ⟨T, ht⟩ := P.fixed g
  refine ⟨S ∪ T, fun i hi => ?_⟩
  change P.π i g (x.val i) = P.unit i
  rw [hs i (fun h => hi (Finset.mem_union_left _ h))]
  exact ht.self_of_nhds i (fun h => hi (Finset.mem_union_right _ h))

/-- A complete realization with dense elementary tensors, their product inner
products and the prescribed simultaneous action. -/
structure Product where
  V : Type w
  [norm : NormedAddCommGroup V]
  [inner : InnerProductSpace ℂ V]
  [complete : CompleteSpace V]
  vec : P.Family → V
  pairing : ∀ x y, ⟪vec x, vec y⟫_ℂ = ∏ᶠ i, ⟪x.val i, y.val i⟫_ℂ
  dense : Dense (Submodule.span ℂ (Set.range vec) : Set V)
  ρ : A →* (V →L[ℂ] V)
  continuous : IsContinuousRepresentation ρ
  isometric : ∀ g x, ‖ρ g x‖ = ‖x‖
  action : ∀ g x, ρ g (vec x) = vec (P.move g x)

attribute [instance] Product.norm Product.inner Product.complete
end UnitaryFactors

/-- Realize a restricted product of unitary factors as a continuous unitary
representation with the specified elementary coefficients. -/
def RestrictedHilbertStatement : Prop :=
  ∀ {A I : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A] [Nonempty I]
    (P : UnitaryFactors.{w} A I), Nonempty P.Product

end Langlands.Endoscopy.GlobalPacket.Exhaustion
