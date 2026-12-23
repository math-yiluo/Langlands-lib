import Langlands.Stabilization.Global.HeckeRegroup
import Langlands.Stabilization.Global.HeckeComponent

/-! # The ordinary character dictionary on a projected test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction

namespace Langlands.Stabilization.Global
open Spectral HeckeRegroup

universe r v w

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar

variable {F : Type} [Field F] [NumberField F] {Y : Site.{r} F} {X : HeckeStage F}
  [LocallyOfFiniteType X.G.X.hom] {D : AdelicTwist F X.G} {K : AdelicLevels F X.G}
  {ram : Finset (FinitePlace F)} {I : Type w}

/-- On a test with the chosen central projection, identify each ordinary
class of nonzero coefficient with a normalized adelic constituent.
Unmatched terms at this radius must be invisible on the test. -/
structure HeckeComponent.Dictionary (C : HeckeComponent Y X)
    (S : AdelicSpectrum.{v,w} D K ram I) (N : AdelicSpectralNorms D)
    (a : I → ℂ) (t : ℝ) (f : X.D.space) (φ : D.Test) where
  theta : D.theta = 1
  omega : D.omega = 1
  compact : D.K = X.D.K
  lift : C.part.A.D.normOne
  project : C.part.A.project lift = (C.restrict f).val
  estimated : C.part.Estimated t lift
  index : C.part.support t ↪ I
  size : ∀ π, N.imaginarySize (S.infinitesimal (index π)) = t
  weight : ∀ π, a (index π) = C.part.data.aDisc π.val
  character : ∀ π, (S.rep (index π)).character φ = π.val.character C.part.dg lift.val
  outside : ∀ i, N.imaginarySize (S.infinitesimal i) = t → i ∉ Set.range index →
    a i = 0 ∨ (S.rep i).character φ = 0

/-- Identify the two invariant traces on each radius and sum the result. -/
def HeckeDictionaryStatement : Prop :=
  HeckeComponentStatement.{r} → HeckeRegroupStatement.{v,w} →
  AdelicUnitSumStatement.{v,w} → AdelicLevelSumStatement.{v,w,0} →
  ∀ {F : Type} [Field F] [NumberField F] {Y : Site.{r} F} {X : HeckeStage F}
    [LocallyOfFiniteType X.G.X.hom] [IsAffineHom X.G.X.hom]
    {D : AdelicTwist F X.G} {K : AdelicLevels F X.G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    (C : HeckeComponent Y X) (S : AdelicSpectrum.{v,w} D K ram I)
    (N : AdelicSpectralNorms D) (a : I → ℂ) (f : X.D.space) (φ : D.Test),
    (∀ t, C.Dictionary S N a t f φ →
      HasSum (fun ν : Shell N t => S.traceAt a ν.val φ) (C.invariant t f) ∧
      C.invariant t f = piece S N a t φ) ∧
    (S.IsSemiFinite N a → (∀ t, 0 ≤ t → Nonempty (C.Dictionary S N a t f φ)) →
      HasSum (fun t : {t : ℝ // 0 ≤ t} => C.invariant t.val f) (S.trace a φ))

end Langlands.Stabilization.Global
