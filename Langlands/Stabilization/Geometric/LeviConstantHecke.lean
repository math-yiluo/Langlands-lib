import Langlands.Stabilization.Geometric.LeviConstantSmooth
import Langlands.Stabilization.Geometric.LeviConstantType

/-! # Assembling Levi integrals into Hecke tests -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricTests LeviInduction
attribute [local instance] partTopology GlobalCentralTorus.domain_group

namespace LeviInduction.Integration

/-- Equal points of the local height domain have equal integral values
for every pair of chosen global lifts. -/
def AgreesOn {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (h : UnipotentRadicalCellsStatement.{u})
    (s : Set I.M.G.Index) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ (a : I.sourceAt i) (b : I.sourceAt j),
    (⟨I.M.G.indices I.M.V i,a⟩ : I.M.Z.Domain I.M.V) = ⟨I.M.G.indices I.M.V j,b⟩ →
    ∀ f, D.value i h f a = D.value j h f b

/-- The map realizes all the chosen integrals and vanishes on the
components with no chosen lift. -/
def RepresentsOn {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (h : UnipotentRadicalCellsStatement.{u})
    (s : Set I.M.G.Index) (C : A.T.space →ₗ[ℂ] I.M.T.space) : Prop :=
  (∀ i ∈ s, ∀ f a, (C f).val ⟨I.M.G.indices I.M.V i,a⟩ = D.value i h f a) ∧
  ∀ (f : A.T.space) (x : I.M.Z.Domain I.M.V), x.1 ∉ I.M.G.indices I.M.V '' s →
    (C f).val x = 0

end LeviInduction.Integration

/-- The component integrals give a unique linear map to Levi Hecke tests,
extended by zero away from the selected components, precisely when the
formulas agree on overlaps. -/
def LeviConstantHeckeStatement : Prop :=
  LeviConstantSupportStatement.{u,v,w,r} → LeviConstantSmoothStatement.{u,v,w,r} →
  LeviConstantTypeStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (h : UnipotentRadicalCellsStatement.{u})
    (s : Set I.M.G.Index) (L : ArchCompact I.M.Z I.M.V) (T : ArchCompact A.Z A.V),
    A.T.space ≤ (hecke A.ζ A.V A.T.arch A.T.center_mem T).space →
    I.M.T.space = (hecke I.M.ζ I.M.V I.M.T.arch I.M.T.center_mem L).space →
    (∀ i ∈ s, D.CompatibleAt i L T) →
    (D.AgreesOn h s ↔ ∃! C, D.RepresentsOn h s C)

end Langlands.Stabilization.Geometric
