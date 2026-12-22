import Langlands.Stabilization.Global.HeckeAssembly
import Langlands.Stabilization.Global.CompatibleFamily

/-! # From simple local transfer to the projection of a global family -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe u i r x y

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : HeckeData F G}

/-- The chosen unit subgroups and the geometric hypotheses for restricted products. -/
structure HeckeData.ProductLevels (D : HeckeData F G) where
  K : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))
  levels : D.CompatibleLevels K
  covers : HeckeData.Covers K
  joint : D.SeparatedInfinity
  separate : ∀ p : FinitePlace F, D.Separated (.inr p)

/-- Local orbital evaluations pulled back to the global regular indices. -/
structure OrbitalPair (X : Type x) (Y : Type y) (R : Type r)
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] where
  transfer : X →ₗ[ℂ] (R → ℂ)
  stable : Y →ₗ[ℂ] (R → ℂ)

/-- The direction of transfer needed at a simple coordinate. -/
def OrbitalPair.Lifts {X : Type x} {Y : Type y} {R : Type r}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (B : OrbitalPair X Y R) : Prop := ∀ g, ∃ f, B.transfer f = B.stable g

namespace FamilySystem

variable (A : FamilySystem.{u,i,r} D L a) (e : A.E) (τ : HeckeData.Symmetries F G)

/-- All rows concern the single embedding specified by `e`. The two unit
values are normalized local orbital integrals before the fundamental lemma. -/
structure ProductRows where
  joint : OrbitalPair (D.infiniteTests τ) ((A.H e).infiniteTests (A.σ e)) (A.Regular e)
  place : ∀ p : FinitePlace F, OrbitalPair (D.localTests τ (.inr p))
    ((A.H e).localTests (A.σ e) (.inr p)) (A.Regular e)
  sourceUnit : FinitePlace F → A.Regular e → ℂ
  stableUnit : FinitePlace F → A.Regular e → ℂ
  weight : A.Regular e → ℂ

namespace ProductRows

variable {A e τ} (B : A.ProductRows e τ)

/-- The factors outside `S` are the prescribed units. Both factorizations
include the same global measure conversion. -/
structure Factors (M : D.ProductLevels) (N : (A.H e).ProductLevels)
    (S : Finset (FinitePlace F)) : Prop where
  source : ∀ (f : D.space) u v, f.val = D.restricted τ M.K S u v →
    ∀ j, ∃ b : ℂ, HasProd (fun p : {p // p ∉ S} => B.sourceUnit p.val j) b ∧
      A.transfer e f j = B.weight j * B.joint.transfer u j *
        (∏ p ∈ S, (B.place p).transfer (v p) j) * b
  target : ∀ (g : A.Test e) u v, g.val = (A.H e).restricted (A.σ e) N.K S u v →
    ∀ j, ∃ b : ℂ, HasProd (fun p : {p // p ∉ S} => B.stableUnit p.val j) b ∧
      A.imageAt e g j = B.weight j * B.joint.stable u j *
        (∏ p ∈ S, (B.place p).stable (v p) j) * b

end ProductRows
end FamilySystem

/-- Reverse range inclusion on an elliptic coordinate from local lifting,
the unit fundamental lemma and product formulas for the actual orbital maps. -/
def FamilyLiftingStatement : Prop :=
  PlaceTestsStatement → FiniteSlicesStatement → StandardModel.FinitePlaceProductStatement →
  HeckeLevelsStatement → RestrictedHeckeStatement → HeckeAssemblyStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : HeckeData F G}
    (A : FamilySystem.{u,i,r} D L a) (e : A.E) (τ : HeckeData.Symmetries F G)
    (M : D.ProductLevels) (N : (A.H e).ProductLevels) (B : A.ProductRows e τ),
    (∃ f : D.symmetric τ, f.val 1 ≠ 0) →
    (∃ V : Finset (FinitePlace F), (∀ p ∉ V, B.sourceUnit p = B.stableUnit p) ∧
      ∀ S, V ⊆ S → B.Factors M N S) →
    B.joint.Lifts → (∀ p, (B.place p).Lifts) → A.Lifts e

end Langlands.Stabilization.Global
