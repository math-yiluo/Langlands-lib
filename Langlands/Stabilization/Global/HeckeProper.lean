import Langlands.Stabilization.Global.HeckeComponent
import Langlands.Stabilization.Global.HeckeComparison

/-! # Proper endoscopic terms of the ordinary discrete trace on Hecke tests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe w u
variable {F : Type} [Field F] [NumberField F] {ι : Type u}

/-- Connected components with Hecke data throughout the ordinary recursion. -/
structure HeckeDiagram (A : Diagram.{w,u} F ι) where
  X : ι → HeckeStage F
  C : ∀ i, HeckeComponent (A.site i) (X i)
  M : ∀ i c, HeckeMatching (X i) (X (A.next i c))
  active : ∀ i, Finset (FinitePlace F) → Finset (ProperClass (A.site i).S)
  R : ∀ i, ℝ → (X i).U.LevelParts (X i).D

namespace HeckeDiagram
variable {A : Diagram.{w,u} F ι} (D : HeckeDiagram A)

def proper (i : ι) : HeckeSystem (D.X i) (ProperClass (A.site i).S) where
  Y c := D.X (A.next i c)
  M := D.M i
  iota c := ((A.site i).S.iota c.val : ℂ)
  active := D.active i

/-- Pull back the recursive difference to the component. This is the
stable form when the site is quasisplit. -/
def residual (i : ι) (t : ℝ) : (D.X i).D.space →ₗ[ℂ] ℂ :=
  (A.residual i t).comp (D.C i).extend

def lower (i : ι) (t : ℝ) : (D.proper i).Forms :=
  fun c => D.residual (A.next i c) t

/-- A match before height restriction gives a common finite realization
of the projected tests with matching strongly regular orbital integrals. -/
def Realizes (i : ι) (c : ProperClass (A.site i).S) : Prop :=
  ∀ f g, (D.M i c).Matches f g →
    ∃ j : (A.link i c).levels.I, ∃ a b,
      ((A.link i c).levels.source j).adelic a = (D.C i).extend f ∧
      ((A.link i c).levels.target j).adelic b = (D.C (A.next i c)).extend g ∧
      IsTransferAt (A.link i c).transfer ((A.link i c).levels.places j) a b

/-- Trace formula and transfer hypotheses before comparison by classes. -/
structure Inputs : Prop where
  admissible : ∀ i, (D.proper i).Admissible
  realizes : ∀ i c, D.Realizes i c
  normalized : ∀ i c, (A.link i c).shift = 0
  trace : ∀ i t, 0 ≤ t → ExpandsAt (D.X i).V ((D.C i).invariant t) (D.R i t)
  spherical : ∀ i, (D.X i).Spherical
  null : ∀ i t, 0 ≤ t → A.LowerNull i t
  stable : ∀ i, (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
    ∀ t, 0 ≤ t → (D.X i).Stable (D.residual i t)

/-- Ordinary comparison on a cofinal system of projected tests. -/
def Comparison (A : Diagram.{w,u} F ι) (i : ι) (t : ℝ) : Prop :=
  ∃ W : Finset (Place F), ∀ M, DiscreteCoverage.Refines (A.site i).level M →
    W ⊆ M.V → ∀ f, A.differenceAt i t M f = 0

structure ProperAt (i : ι) (t : ℝ) : Prop where
  transfer : ∀ c f g, (D.M i c).Matches f g →
    A.transferred i c t ((D.C i).extend f) = D.lower i t c g
  vanishes : ∀ S, (D.X i).V ⊆ S → ∀ f : (D.X i).Level S, ∀ c ∉ D.active i S,
    A.transferred i c t ((D.C i).extend (includeLevel f)) = 0
  subtract : (D.proper i).Total ((D.C i).invariant t - D.residual i t) (D.lower i t)
  quasi : (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
    HeckeStage.StableReduction.{0} (D.X i) (D.residual i t)
  children : ∀ c, HeckeStage.StableReduction.{0} ((D.proper i).Y c) (D.lower i t c)
  other : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit → Comparison A i t →
    D.residual i t = 0 ∧ (D.proper i).Total ((D.C i).invariant t) (D.lower i t)

end HeckeDiagram

/-- The ordinary recursion gives the proper part of (3.2.3) at each
level, together with the reductions used for stable Hecke expansions. -/
def HeckeProperStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
    (D : HeckeDiagram A), D.Inputs → ∀ i t, 0 ≤ t → D.ProperAt i t

end Langlands.Stabilization.Global
