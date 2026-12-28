import Langlands.Stabilization.Geometric.ParabolicDistribution
import Langlands.Stabilization.Geometric.LeviConstantSmooth

/-! # Smooth Levi tests before compact averaging -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric
open GeometricTests LeviInduction
attribute [local instance] partTopology GlobalCentralTorus.domain_group LeviInduction.domainMeasurable

/-- The central law, smoothness and compact support modulo the center
on a single height component, without a compact type restriction. -/
def GeometricTests.RegularPart {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : Z.Character}
    (T : GeometricTests ζ V) (j : G.Indices V) (g : Z.domain V j → ℂ) : Prop :=
  (∀ t x, g (⟨_,T.center_mem j t⟩ * x) = (ζ.onPlaces V t : ℂ)⁻¹ * g x) ∧
  (∀ x, SmoothAtPart g x) ∧
  ∃ C : Set (Z.domain V j), IsCompact C ∧ ∀ x ∈ closure (Function.support g),
    ∃ y ∈ C, ∃ t, x = (⟨_,T.center_mem j t⟩ : Z.domain V j) * y

/-- The normalized radical integrals for compact conjugators are smooth
tests on the source component with one common compact support bound
modulo the central torus. -/
def LeviSliceRegularStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (i : I.M.G.Index)
    (h : UnipotentRadicalCellsStatement.{u}) (f : A.T.space),
    SmoothOnDomain A.Z A.V f.val → CompactSupportMod A.Z A.V f.val →
    let T := D.factors i h
    let F₀ := fun x : I.targetAt i => f.val ⟨A.G.indices A.V (I.embedding.index i),x⟩
    let s := fun (k : D.K i) (x : I.sourceAt i) => T.normalizedSlice F₀ k.val (Integration.inclusion i x)
    ∃ C : Set (I.sourceAt i), IsCompact C ∧ ∀ k : D.K i,
      I.M.T.RegularPart (I.M.G.indices I.M.V i) (s k) ∧
      ∀ x ∈ closure (Function.support (s k)), ∃ y ∈ C, ∃ t : I.M.Z.Points I.M.V,
        x = (⟨_,I.M.T.center_mem (I.M.G.indices I.M.V i) t⟩ : I.sourceAt i) * y

end Langlands.Stabilization.Geometric
