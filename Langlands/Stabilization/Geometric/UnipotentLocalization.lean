import Langlands.Stabilization.Geometric.AdmissibleUnipotentIndependence
import Langlands.Stabilization.Geometric.CentralTranslates
import Langlands.Stabilization.Geometric.UnipotentCoefficients
import Langlands.Stabilization.Geometric.TranslateFiniteness

/-! # Projection to one central translate at a finite place -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S}

/-- A clopen set of local points invariant under geometric conjugation across
components and translation by the common central torus. -/
def GlobalCentralTorus.StableClopen (Z : GlobalCentralTorus G) (w : Place F)
    (U : Set (G.localGroup w).toMultipleGroup.points) : Prop :=
  (∀ i : (G.localGroup w).Index,
    letI := ((G.localGroup w).component i).pointTopology
    IsClopen {x : ((G.localGroup w).component i).points | ⟨i, x⟩ ∈ U}) ∧
  ∀ x y : (G.localGroup w).toMultipleGroup.points, ∀ t : Z.LocalPoints w,
    (G.localGroup w).toMultipleGroup.GeometricallyConjugate (i := x.1) (j := y.1)
      x.2 (rationalPoints.map ((Z.localTorus w).embed y.1) t * y.2) →
    (x ∈ U ↔ y ∈ U)

/-- Projection to a tagged local point. -/
def GlobalKGroup.taggedPoint (G : GlobalKGroup F) (S : Finset (Place F)) (w : S)
    (x : G.Points S) : (G.localGroup w.val).toMultipleGroup.points :=
  ⟨x.1 w, x.2 w⟩

/-- Closure under multiplication by stable, torus-invariant clopen indicators
at one place. -/
def GeometricTests.StableCutoffs (T : GeometricTests ζ S) (w : S) : Prop :=
  ∀ U, Z.StableClopen w.val U → ∀ f : T.space,
    ((G.taggedPoint S w ∘ GeometricTests.forgetHeight Z S) ⁻¹' U).indicator f.val ∈ T.space

/-- Stable nullity is detected by forms supported over single geometric
conjugacy classes modulo the central torus at the indicated place. -/
def DistributionBasis.StableOrbitalKernels (D : DistributionBasis ζ S T) (w : S) : Prop :=
  ∃ B : Set (T.space →ₗ[ℂ] ℂ),
    (∀ L ∈ B, ∃ A : Set (G.Points S),
      (∀ x ∈ A, ∀ y ∈ A, ∃ t : Z.LocalPoints w.val,
        (G.localGroup w.val).toMultipleGroup.GeometricallyConjugate
          (i := x.1 w) (j := y.1 w) (x.2 w)
          (rationalPoints.map ((Z.localTorus w.val).embed (y.1 w)) t * y.2 w)) ∧
      ∀ f : T.space, Disjoint (T.support f) A → L f = 0) ∧
    ∀ f : T.space, f ∈ D.stablyNull ↔ ∀ L ∈ B, L f = 0

/-- Only finitely many classes can contribute on any support contained in
the support of a fixed test. A single finite-place cutoff isolates any one
class simultaneously for both unipotent bases. -/
def UnipotentLocalizationStatement
    (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F))
    (T : GeometricTests ζ S) (D : DistributionBasis ζ S T) (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z S T.space)
    (v : FinitePlace F) (hv : Sum.inr v ∈ S)
    (_hcompact : T.CompactModTorus) (_hcut : T.StableCutoffs ⟨Sum.inr v, hv⟩) : Prop :=
  let w : S := ⟨Sum.inr v, hv⟩
  let τ := Q.classTranslate T hT
  T.WeylCutoffs w ∧ (D.StableOrbitalKernels w → D.StableFibreKernels w) ∧
  ∀ f : T.space, ∃ s : Finset (Q.BoundedQuotient Z S),
    (∀ g : T.space, T.support g ⊆ T.support f → ∀ y ∉ s,
      (∀ α ∈ D.Γunip, D.invariant α (τ y g) = 0) ∧
      (∀ β ∈ D.ΔEunip, D.endoscopic β (τ y g) = 0)) ∧
    ∀ z : Q.BoundedQuotient Z S, ∃ U, Z.StableClopen w.val U ∧ ∃ g : T.space,
      g.val = ((G.taggedPoint S w ∘ GeometricTests.forgetHeight Z S) ⁻¹' U).indicator f.val ∧
      T.support g ⊆ T.support f ∧
      (D.StableOrbitalKernels w → f ∈ D.stablyNull → g ∈ D.stablyNull) ∧
      ∀ y : Q.BoundedQuotient Z S,
        (∀ α ∈ D.Γunip, D.invariant α (τ y g) = if y = z then D.invariant α (τ y f) else 0) ∧
        (∀ β ∈ D.ΔEunip, D.endoscopic β (τ y g) = if y = z then D.endoscopic β (τ y f) else 0)

end Langlands.Stabilization.Geometric
