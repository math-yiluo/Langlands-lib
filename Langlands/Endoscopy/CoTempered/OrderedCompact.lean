import Langlands.Endoscopy.CoTempered.OrderedCoefficients

/-! # Testing deformation in a fixed compact picture -/

noncomputable section
open CategoryTheory Filter Topology
namespace Langlands.Endoscopy.CoTempered
universe g r

namespace OrderedCompact
variable {G : Type g} [Group G] [TopologicalSpace G]
    {X Y : SmoothRep.{0,g,max (g+1) r} ℂ G}

/-- Near the origin only test the specified scalar coefficients. -/
def Tested (ρ : ℂ → Representation ℂ G X) (σ : ℂ → Representation ℂ G Y)
    (S : Set (Module.Dual ℂ Y)) (f : X ⟶ Y) : Prop :=
  ∃ T : ℂ → X →ₗ[ℂ] Y, T 0 = (SmoothRep.hom f).toLinearMap ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), ∀ g x, T z (ρ z g x) = σ z g (T z x)) ∧
    ∀ x φ, φ ∈ S → ContinuousAt (fun z => φ (T z x)) 0

end OrderedCompact

/-- In a fixed compact picture, admissibility at zero, bijectivity of the
second map there, and generic source irreducibility suffice for the two
regular families. A separating set of scalar tests suffices. -/
def OrderedCompactStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G]
    {X Y : SmoothRep.{0,g,max (g+1) r} ℂ G} (f k : X ⟶ Y)
    (K : OpenSubgroup G) (ρ : ℂ → Representation ℂ G X) (σ : ℂ → Representation ℂ G Y)
    (S : Set (Module.Dual ℂ Y)),
    ρ 0 = X.representation → σ 0 = Y.representation →
    (∀ z g, g ∈ K → ρ z g = X.representation g) →
    (∀ z g, g ∈ K → σ z g = Y.representation g) →
    Y.IsAdmissible → Function.Bijective (SmoothRep.hom k) →
    (∀ y : Y, (∀ φ ∈ S, φ y = 0) → y = 0) →
    (∃ᶠ z in 𝓝[≠] (0 : ℂ), (ρ z).IsIrreducible) →
    OrderedCompact.Tested ρ σ S f → OrderedCompact.Tested ρ σ S k →
    OrderedCoefficients.Varies.{g,r} f k

end Langlands.Endoscopy.CoTempered
