import Langlands.Stabilization.Geometric.UnipotentClass
import Langlands.Stabilization.Geometric.Descent.InvariantExpansion

/-! # Central projection of the ordinary unipotent coefficients -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open Descent

attribute [local instance] GeometricTests.partTopology

/-- Compare the raw unipotent coefficient with the coefficient before central
projection at a rational representative, using the scale between the integrals. -/
def Descent.InvariantRow.FromUnipotent
    {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {S : Finset (Place F)} {T : GeometricTests χ S} {D : DistributionBasis χ S T}
    (y : InvariantRow D) (K : ∀ i, Levels (G.component i).G)
    {B : Type t} (P : D.UnipotentLifts B) (a : B → ℂ) (b : B) : Prop :=
  ∃ z : ℂˣ, (∀ f : T.space,
    OrbitalLift.value y.measure f = (z : ℂ) * OrbitalLift.value (P.measure b) f) ∧
    y.raw = invariantWeight (G.component y.rep.i).reductive S (K y.rep.i) y.rep.s *
      (Nat.card (y.rep.pair.stabilizer S) : ℂ)⁻¹ * (a b / (z : ℂ))

/-- Simultaneous classes over the unipotent part, and projection of a finite
raw expansion using the ordinary descent formula at each contributing class. -/
def UnipotentCentralProjectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    (q : GlobalCentralExtension G Q) {χ : q.globalKernel.Character}
    {S : Finset (Place F)} {T : GeometricTests χ S} (D : DistributionBasis χ S T)
    (K : ∀ i, Levels (G.component i).G), (∀ i, HyperspecialOutside S (K i)) →
    (∀ p : RationalOrbit χ S, D.orbital p.orbitalClass ∈ D.Γunip →
      (∀ g, RationalPair.InNeutral S G p.i p.s g) ∧
      Nat.card (p.pair.stabilizer S) = 1 ∧
      Nat.card (p.pair.unitStabilizer S q.kernel (K p.i)) = 1 ∧
      ∀ p' : RationalOrbit χ S, D.orbital p'.orbitalClass ∈ D.Γunip →
        (SameRationalClass q S K ⟨p.i, p.s, p.pair⟩ ⟨p'.i, p'.s, p'.pair⟩ ↔
          p.unipotentFactorClass = p'.unipotentFactorClass)) ∧
    ∀ e ∈ D.Γunip, ∀ Y : InvariantExpansion D e K,
      Subsingleton Y.I ∧
      (Nonempty Y.I ↔ ∃ p : RationalOrbit χ S,
        D.orbital p.orbitalClass = e ∧ p.pair.Meets S (K p.i)) ∧
      ∀ {B : Type t} [Fintype B] (P : D.UnipotentLifts B) (a : B → ℂ)
        (C : CoefficientFamilies.{u,v,w,r} D), Y.Projects C →
        (∀ b, a b ≠ 0 → (P.rep b).pair.Meets S (K (P.rep b).i)) →
        (∀ b b', a b ≠ 0 → a b' ≠ 0 →
          (P.rep b).unipotentFactorClass = (P.rep b').unipotentFactorClass → b = b') →
        (∀ j, (Y.row j).raw ≠ 0 →
          ∃ b, (Y.row j).rep.unipotentFactorClass = (P.rep b).unipotentFactorClass) →
        (∀ j b, (Y.row j).rep.unipotentFactorClass = (P.rep b).unipotentFactorClass →
          (Y.row j).FromUnipotent K P a b) →
        P.ProjectsAt C a e

end Langlands.Stabilization.Geometric
