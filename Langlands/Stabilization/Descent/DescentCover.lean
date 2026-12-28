import Langlands.Stabilization.Descent.DescentElimination
import Langlands.Stabilization.Descent.ChamberFibre

/-! # Elimination of the simply connected covers in MW VII.8.3 -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global StableParameters Filter Endoscopy.Weighted.OrbitalGerm
open scoped Classical CategoryTheory.MonObj

universe u v w

namespace DescentAssembly.Family

variable {F : Type} [Field F] [NumberField F] {P : DescentPlaces F} {V : Finset (Place F)}
  {R : Finset P.D.Y} (Y : Family P V R)

/-- Descended tests and their pullbacks. The simply connected expansions
can depend on the auxiliary representative through the hyperspecial levels. -/
structure Cover where
  C : Coordinates F
  p : Pair C
  chambers : Chambers C
  normalized : chambers.Normalized p
  base : R → GeometricCoefficients.Input F V
  params : ∀ d, (base d).Parameters
  point : ∀ d, (base d).Point
  one : ∀ d, (point d).val = 1
  f : ∀ d, (base d).ordinary.Q
  sc : ∀ W d, Y.U W d → DescentIdentity.Expansion.{w} F V
  pull : ∀ W d a, (base d).ordinary.Q →ₗ[ℂ] (sc W d a).input.ordinary.Q

namespace Cover

variable {Y} (Z : Y.Cover)

abbrev Weyl := Z.C.central Z.p.mu

def unipotent (d : R) : Dist (Z.base d).ordinary :=
  (Z.params d).invariant ((Z.params d).chi ⟨_, Set.mem_range_self (Z.point d)⟩)

/-- Combining the ordinary comparison and stabilization at the identity
with the forgetful map and transfer comparisons of VII.8.2. -/
def Matches (W : Finset (Place F)) (d : R) (a : Y.U W d) : Prop :=
  let E := Z.sc W d a
  Nonempty (E.Weyl ≃ Z.Weyl) ∧ E.Ordinary ∧ E.endoscopic = E.invariant ∧
    ∃ L : Y.Forget d E, ∀ h : Y.Indices d,
      (Y.o h.val).unipotent (Y.test W d a h) = E.transfer (L.q h) (Z.pull W d a (Z.f d))

/-- The average of the dual pullbacks with the character of the auxiliary
representative, before multiplying by the separate character of `b`. -/
def average (W : Finset (Place F)) (d : R) : Dist (Z.base d).ordinary :=
  (Nat.card (Y.U W d) : ℂ)⁻¹ • ∑ a, (Y.ω (Y.s W d a) : ℂ) •
    (Z.pull W d a).dualMap (Z.sc W d a).invariant

/-- The numerical specialization of the distribution identity VII.4.3 for
the simply connected cover, where its modified Tamagawa number is one. -/
def Comparison (W : Finset (Place F)) (d : R) : Prop :=
  let m := Y.m d
  Z.average W d = (↑((m.τ * (ZLattice.covolume m.lattice m.μ)⁻¹)⁻¹) : ℂ) • Z.unipotent d

/-- Remaining rational contribution after the volume cancellation. -/
def contribution (W : Finset (Place F)) (d : R) : ℂ :=
  ((Y.m d).G.index : ℂ)⁻¹ * (Y.ω (Y.b W d) : ℂ) * Z.unipotent d (Z.f d)

end Cover
end DescentAssembly.Family

/-- The reduction to VII.8.3(1) with the two common prefactors of VII.8.1
restored. The starting equation is the reordering of VII.8.1. -/
def DescentCoverStatement : Prop :=
  DescentIdentityStatement.{w} → DescentEliminationStatement.{u,v,w} →
  ∀ {F : Type} [Field F] [NumberField F] {P : DescentPlaces F} {V : Finset (Place F)}
    [Fintype (P.Profile V)] {R : Finset P.D.Y} (Y : DescentAssembly.Family.{u,v} P V R)
    (Z : DescentAssembly.Family.Cover.{w,u,v} Y),
    (∀ᶠ W in atTop, V ⊆ W ∧ (∑ h, Y.localSum h) = Y.rationalSum W) →
    (∀ d, (Y.m d).τ ≠ 0) →
    (∀ d, ∀ᶠ W in atTop, (∀ a, Z.Matches W d a) ∧ Z.Comparison W d) →
    ∀ᶠ W in atTop, V ⊆ W ∧
      (∀ d, (Nat.card (Y.U W d) : ℂ)⁻¹ * (∑ a, (Y.weight W d a : ℂ) * Y.X W d a) =
        (Nat.card Z.Weyl : ℂ) * (Y.ω (Y.b W d) : ℂ) * Z.average W d (Z.f d)) ∧
      (Nat.card Z.Weyl : ℂ)⁻¹ * (Nat.card (Z.chambers.fix Z.p) : ℂ)⁻¹ * (∑ h, Y.localSum h) =
        (Nat.card (Z.chambers.fix Z.p) : ℂ)⁻¹ * ∑ d, Z.contribution W d

end Langlands.Stabilization.Descent
