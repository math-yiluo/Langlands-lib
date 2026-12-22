import Langlands.Stabilization.Geometric.OrbitalLift
import Langlands.Stabilization.Geometric.InvariantLevel

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {B : Type t}

/-- Rational representatives in the unipotent range, each equipped with
an orbital measure and its ratio to the basis distribution. -/
structure DistributionBasis.UnipotentLifts (D : DistributionBasis ζ S T) (B : Type t) where
  rep : B → Descent.RationalOrbit ζ S
  unip : ∀ b, D.orbital (rep b).orbitalClass ∈ D.Γunip
  measure : ∀ b, OrbitalLift.QuotientMeasure (rep b).heightPoint
  ratio : B → ℂˣ
  realizes : ∀ b, (rep b).HasOrbitalRatio D (measure b) (ratio b)

namespace DistributionBasis.UnipotentLifts

variable (P : D.UnipotentLifts B)

/-- Coordinates of the projection of one orbital measure. -/
def coord (γ : D.Γ) (b : B) : ℂ :=
  if D.orbital (P.rep b).orbitalClass = γ then P.ratio b else 0

/-- Equality of the elliptic coefficient at a specified index with the
projection of a finite family of raw coefficients. -/
def ProjectsAt [Fintype B] (C : CoefficientFamilies.{u,v,w,r} D) (a : B → ℂ) (γ : D.Γ) : Prop :=
  C.aEll γ = ∑ b, a b * P.coord γ b

theorem coord_apply (b : B) (f : T.space) :
    (∑ᶠ γ, P.coord γ b * D.invariant γ f) = OrbitalLift.value (P.measure b) f := by
  rw [finsum_eq_single _ (D.orbital (P.rep b).orbitalClass), (P.realizes b).value_eq]
  · simp [coord]
  · intro γ hγ
    simp [coord, Ne.symm hγ]

theorem projectsAt_iff [Fintype B] (C : CoefficientFamilies.{u,v,w,r} D) (a : B → ℂ) (γ : D.Γ) :
    P.ProjectsAt C a γ ↔ C.aEll γ =
      ∑ b with D.orbital (P.rep b).orbitalClass = γ, a b * (P.ratio b : ℂ) := by
  simp only [ProjectsAt, coord, Finset.sum_filter, mul_ite, mul_zero]

end DistributionBasis.UnipotentLifts

variable [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F}

/-- A family at the enlarged set of places whose classes factor into
an orbital class at the original places and a bounded class at the rest. -/
structure CoefficientCase.Enlargement.SplitLifts (Y : A.Enlargement S) (B : Type t)
    extends Y.D.UnipotentLifts B where
  original : B → A.ζ.OrbitalClass A.V
  added : B → A.Z.unramifiedClasses A.V S
  factors : ∀ b, (rep b).orbitalClass = Y.P.productClass (original b) (added b)

end Langlands.Stabilization.Geometric
