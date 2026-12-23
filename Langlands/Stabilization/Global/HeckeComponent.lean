import Langlands.Stabilization.Global.HeckeMatching
import Langlands.Stabilization.Ordinary.Spectral.DiscreteComparison

/-! # The ordinary discrete distribution on one connected component -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction AdelicDiscrete

namespace Langlands.Stabilization.Global

universe w
variable {F : Type} [Field F] [NumberField F]

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar

/-- A presentation of the connected Hecke space on a component. The central
datum agrees with the one used for projection, and the restriction to the
height domain admits a norm-one Hecke lift. -/
structure HeckeComponent (Y : Site.{w} F) (X : HeckeStage F) where
  index : Y.S.G.Index
  iso : (Y.S.G.component index).G ≅ X.G
  ordinary : X.D.θ = .refl _
  centre : (Y.data.component index).A.Z.map
    (AdelicGroupPoints.map F _ _ iso.hom).toMonoidHom = X.D.X
  character : ∀ z : (Y.data.component index).A.Z, ∀ hz : AdelicGroupPoints.map F _ _ iso.hom
    z.val ∈ X.D.X, (X.D.χ ⟨_, hz⟩ : ℂ) = ((Y.data.component index).A.ζ z : ℂ)
  lifts : ∀ f : X.D.space, (fun x : CentralFibre.domain (Y.data.component index).A.Z =>
    f.val (AdelicGroupPoints.map F _ _ iso.hom x.val)) ∈ (Y.data.component index).A.project.range

namespace HeckeComponent
variable {Y : Site.{w} F} {X : HeckeStage F} (C : HeckeComponent Y X)

abbrev part := Y.data.component C.index

/-- Restriction to the ordinary height domain in the indicated component. -/
def restrict : X.D.space →ₗ[ℂ] C.part.A.project.range where
  toFun f := ⟨_, C.lifts f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Zero on every other adelic component. -/
def extend : X.D.space →ₗ[ℂ] Y.Test :=
  (LinearMap.single ℂ (fun i => (Y.data.component i).A.project.range) C.index).comp C.restrict

def invariant (t : ℝ) : X.D.space →ₗ[ℂ] ℂ := (Y.ordinary t).comp C.extend

/-- Any estimated norm-one lift gives the same discrete trace and the
same character expansion on the chosen component. -/
def OnComponent (t : ℝ) (f : X.D.space) : Prop :=
  ∀ g : C.part.A.D.normOne, C.part.A.project g = (C.restrict f).val → C.part.Estimated t g →
    C.invariant t f = C.part.projected t g ∧
    HasSum (fun π : C.part.support t =>
      C.part.data.aDisc π.val * π.val.character C.part.dg g.val) (C.invariant t f)

end HeckeComponent

/-- Component restriction of the ordinary discrete trace, also at cofinally
many finite sets of places. -/
def HeckeComponentStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Y : Site.{w} F} {X : HeckeStage F}
    (C : HeckeComponent Y X) (f : X.D.space),
    C.extend f C.index = C.restrict f ∧
    (∀ j, j ≠ C.index → C.extend f j = 0) ∧
    (∀ t : ℝ, C.OnComponent t f ∧
      ∃ g : C.part.A.D.normOne, C.part.A.project g = (C.restrict f).val ∧ C.part.Estimated t g) ∧
    ∀ W : Finset (Place F), ∃ M : Y.data.Level, DiscreteCoverage.Refines Y.level M ∧
      W ⊆ M.V ∧ ∃ u : M.Tests, AdelicDiscrete.extend M u = C.extend f ∧
        ∀ t : ℝ, discreteAt Y.data M t u = C.invariant t f

end Langlands.Stabilization.Global
