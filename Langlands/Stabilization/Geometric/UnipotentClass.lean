import Langlands.Stabilization.Geometric.RationalUnipotentOrbit
import Langlands.Stabilization.Geometric.AdmissibleTests

/-! # The rational indexing of a unipotent orbital label -/

noncomputable section

open Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open Descent

/-- The global component and the full local conjugacy class of the
unipotent factor of a rational representative. -/
def Descent.RationalOrbit.unipotentFactorClass
    {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    (a : RationalOrbit ζ S) : Σ i, ConjClasses (G.ComponentPoints S (G.indices S i)) :=
  ⟨a.i, ConjClasses.mk (G.rationalAt S a.i (a.s⁻¹ * a.x))⟩

/-- Over a unipotent label the two stabilizer factors and the indicator
are trivial. The full local class of the unipotent factor classifies the
label and occurs with a purely unipotent representative. -/
def UnipotentClassStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)
    (K : ∀ i, Levels (G.component i).G), (∀ i, HyperspecialOutside S (K i)) →
    ∀ a : RationalOrbit ζ S, D.orbital a.orbitalClass ∈ D.Γunip →
      (G.component a.i).Elliptic a.s ∧ D.orbital a.orbitalClass ∈ D.Γell ∧
      D.admissibleΓ (D.orbital a.orbitalClass) ∧
      invariantWeight (G.component a.i).reductive S (K a.i) a.s = 1 ∧
      (∀ H : Subgroup (RationalComponents (G.component a.i).reductive a.s), Nat.card H = 1) ∧
      classStabilizer (Z.central a.i) a.s = ⊥ ∧
      (∀ b : RationalOrbit ζ S, D.orbital b.orbitalClass ∈ D.Γunip →
        (D.orbital a.orbitalClass = D.orbital b.orbitalClass ↔
          a.unipotentFactorClass = b.unipotentFactorClass)) ∧
      ∃ b : RationalOrbit ζ S, b.s = 1 ∧
        (⟨b.i, b.x⟩ : Σ i, (G.component i).points) = ⟨a.i, a.s⁻¹ * a.x⟩ ∧
        D.orbital b.orbitalClass = D.orbital a.orbitalClass ∧
        ((∃ g, ConjugatesOutside S (K b.i) b.x g) ↔ ∃ g, ConjugatesOutside S (K a.i) a.x g)

end Langlands.Stabilization.Geometric
