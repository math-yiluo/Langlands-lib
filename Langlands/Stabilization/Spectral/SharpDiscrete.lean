import Langlands.Stabilization.Spectral.SharpLevels
import Langlands.Stabilization.Spectral.AdelicDiscreteModel

/-! # Sharp decomposition of the discrete trace at fixed infinitesimal character -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open Global GroupScheme TraceFormula.TwistedDiscrete AdelicTwist.Stability

universe v w t z

namespace Sharp

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {A : GlobalAction.{t} D}
  {M : Type z} [AddCommGroup M] [Module ℂ M] {T : TraceAction A M}
  {ram : Finset (FinitePlace F)}

/-- A pure representative on the adelic group with the specified invariant
classes at the displayed places and the level units elsewhere. -/
def Represents (K : AdelicLevels F G) (V : Finset (FinitePlace F))
    (f : A.Factors (places V)) (g : D.Test) : Prop :=
  ∃ h : ∀ u : Place F, PlaceGroupPoints F G u → ℂ, Decomposed K V h g ∧
    ∀ u : ↥(places V), ∃ p : (A.diagram u).source.Test,
      (A.diagram u).source.classOf p = f u ∧
      ∀ x, h u (AdelicTwist.localPoints G u x) = (A.action u).value p x

/-- Comparison of the local invariant spaces with adelic tests and
their classes in the space on which the sharp action is defined. -/
structure DiscreteTests (K : AdelicLevels F G) (B : TensorSystem T (places ram)) where
  classOf : D.Test → M
  units : ∀ p ∉ ram, (A.action (.inr p)).IsUnit
    ((K.L p).toSubgroup.comap (AdelicTwist.localPoints G (.inr p)).toMonoidHom) (B.unit (.inr p))
  lift : ∀ V : Finset (FinitePlace F), ram ⊆ V → A.Factors (places V) → D.Test
  represents : ∀ V hr f, Represents K V f (lift V hr f)
  assembles : ∀ V, ram ⊆ V → ∀ (f : A.Factors (places V)) (g : D.Test),
    Represents K V f g → classOf g = B.tensor (places V) f

variable [IsAffineHom G.X.hom] {K : AdelicLevels F G} {B : TensorSystem T (places ram)}

/-- The sum over outside spherical characters at parameter zero in X.5.1. -/
def DiscreteTests.disc (R : DiscreteTests K B) (P : AdelicDiscreteModel D)
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) (V : Finset (FinitePlace F))
    (hr : ram ⊆ V) (f : A.Factors (places V)) : ℂ :=
  ∑' c, P.value K V ν c (R.lift V hr f) 0

end Sharp

open Sharp

/-- X.6.3 for the normalized discrete trace at fixed `ν`, with the
comparison of the full trace at `ν` to an invariant functional as input. -/
def SharpDiscreteStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] {D : AdelicTwist F G}
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {A : GlobalAction.{t} D} {M : Type z} [AddCommGroup M] [Module ℂ M]
    {T : TraceAction A M} {B : TensorSystem T (places ram)}
    (R : DiscreteTests K B) (P : AdelicDiscreteModel D)
    (S : AdelicSpectrum.{v,w} D K ram I) (N : AdelicSpectralNorms D) (d : I → ℂ)
    (ν : CanonicalInfinitesimalCharacter F G D.smooth),
    P.Realizes K S N d → (∀ g, T.trace (R.classOf g) = S.traceAt d ν g) →
    ∀ {V U : Finset (FinitePlace F)} (hr : ram ⊆ V) (h : V ⊆ U),
    A.Large (places U) → ∀ f : A.Factors (places V),
    (∀ g, Represents K V f g →
      (Function.support (fun c => P.value K V ν c g 0)).Finite ∧
      HasSum (fun c => P.value K V ν c g 0) (B.value f) ∧
      R.disc P ν V hr f = S.traceAt d ν g) ∧
    Finite (A.C (places V)) ∧
    (∀ ξ : Characters D (places V), (¬ ∃ χ : A.C (places V), GlobalAction.Extends χ ξ) →
      R.disc P ν V hr (B.project ξ f) = 0) ∧
    (A.Large (places V) →
      R.disc P ν V hr f = ∑' χ : A.C (places V), R.disc P ν V hr (B.globalProject χ f)) ∧
    (A.Large (places V) → ∀ χ : A.C (places V),
      R.disc P ν V hr (B.globalProject χ f) =
        R.disc P ν U (hr.trans h) (B.globalProject χ (GlobalAction.enlarge B.unit (places U) f)))

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpDiscreteStatement
