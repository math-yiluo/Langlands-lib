import Langlands.Stabilization.Geometric.LeviConstantHecke
import Langlands.Stabilization.Geometric.UnipotentOriginalPlaces

/-! # Identifying constant terms by their componentwise invariant pairings -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricTests LeviInduction
attribute [local instance] partTopology GlobalCentralTorus.domain_group

/-- Closure of the relation under changing a Levi representative without
changing any of its invariant values. -/
def LeviInduction.SaturatedConstantTerm {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} (I : LeviInduction A) : Prop :=
  ∀ f g g', I.constantTerm f g →
    (∀ b, I.M.D.invariant b g = I.M.D.invariant b g') → I.constantTerm f g'

/-- The invariant pairing of the Levi test given by the linear map with
any source basis distribution equals the induced pairing. -/
def LeviInduction.AdjointIdentity {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} (I : LeviInduction A)
    (C : A.T.space →ₗ[ℂ] I.M.T.space) : Prop :=
  ∀ b f, (∑ᶠ q, (I.indΓ b q).val f) = I.M.D.invariant b (C f)

/-- Containment of both archimedean compacts in the product compact gives
the compatibility needed for finite type. For the resulting linear map on all
components the adjoint identities characterize realization
when the relation is saturated. -/
def LeviConstantPlacesStatement : Prop :=
  LeviConstantSupportStatement.{u,v,w,r} → LeviConstantSmoothStatement.{u,v,w,r} →
  LeviConstantTypeStatement.{u,v,w,r} → LeviConstantHeckeStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.PlaceIntegral) (h : UnipotentRadicalCellsStatement.{u})
    (L : ArchCompact I.M.Z I.M.V) (T : ArchCompact A.Z A.V),
    A.T.space ≤ (hecke A.ζ A.V A.T.arch A.T.center_mem T).space →
    I.M.T.space = (hecke I.M.ζ I.M.V I.M.T.arch I.M.T.center_mem L).space →
    (∀ i, T.group (A.G.indices A.V (I.embedding.index i)) ≤ D.integration.K i) →
    (∀ i, ∀ s : L.group (I.M.G.indices I.M.V i),
      (Integration.inclusion i s.val).val ∈ D.integration.K i) →
    (∀ i, D.integration.CompatibleAt i L T) ∧
    ∃! C : A.T.space →ₗ[ℂ] I.M.T.space,
      D.integration.RepresentsOn h Set.univ C ∧
      (D.Realizes h → I.AdjointIdentity C) ∧
      (I.SaturatedConstantTerm → I.AdjointIdentity C → ∀ f, I.constantTerm f (C f)) ∧
      ((∀ f, I.constantTerm f (C f)) → D.Realizes h)

end Langlands.Stabilization.Geometric
