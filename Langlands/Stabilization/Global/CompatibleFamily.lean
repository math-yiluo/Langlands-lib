import Langlands.Stabilization.Global.Hecke
import Langlands.Endoscopy.Data.Basic
import Langlands.Endoscopy.Tempered.SupplementaryVanishing

/-! # Elliptic coordinates of a compatible family of adelic tests -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data Langlands.Endoscopy.Tempered

namespace Langlands.Stabilization.Global

universe u i r s h m j

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]

/-- The coordinate `e` specifies the endoscopic datum, including the choice of
embedding. The two orbital maps have the same strongly regular row indices. -/
structure FamilySystem (D : HeckeData F G) (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n) where
  E : Type i
  datum : E → EndoscopicDatum L a
  elliptic : ∀ e, (datum e).IsElliptic
  group : E → GroupScheme (Spec (CommRingCat.of F))
  [affine : ∀ e, IsAffine (group e).X.left]
  H : ∀ e, HeckeData F (group e)
  σ : ∀ e, HeckeData.Symmetries F (group e)
  Regular : E → Type r
  transfer : ∀ e, D.space →ₗ[ℂ] (Regular e → ℂ)
  stable : ∀ e, (H e).space →ₗ[ℂ] (Regular e → ℂ)

attribute [instance] FamilySystem.affine

namespace FamilySystem

variable {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    (A : FamilySystem.{u,i,r} D L a)

abbrev Test (e : A.E) := ↥((A.H e).symmetric (A.σ e))

/-- Stable image of the symmetric Hecke space. -/
def imageAt (e : A.E) : A.Test e →ₗ[ℂ] (A.Regular e → ℂ) :=
  (A.stable e).comp (Submodule.inclusion (fun _ h => h.1))

/-- Simultaneous matching for a single source. -/
def Matches (f : D.space) (g : ∀ e, A.Test e) : Prop :=
  ∀ e, A.transfer e f = A.imageAt e (g e)

/-- Arthur (3.4.11), in the common-source description on p. 151. -/
def compatible : Submodule ℂ (∀ e, A.Test e) where
  carrier := {g | Set.Finite {e | g e ≠ 0} ∧ ∃ f, A.Matches f g}
  zero_mem' := by
    refine ⟨by simp, 0, fun e => ?_⟩
    simp
  add_mem' := by
    rintro g h ⟨sg, f, hf⟩ ⟨sh, t, ht⟩
    refine ⟨(sg.union sh).subset ?_, f + t, fun e => ?_⟩
    · intro e he
      change g e ≠ 0 ∨ h e ≠ 0
      by_contra! hz
      exact he (by simp [hz.1, hz.2])
    · simp only [Pi.add_apply, map_add, hf e, ht e]
  smul_mem' := by
    rintro c g ⟨sg, f, hf⟩
    refine ⟨sg.subset ?_, c • f, fun e => ?_⟩
    · intro e he h
      exact he (by simp [show g e = 0 from h])
    · simp only [Pi.smul_apply, map_smul, hf e]

abbrev Fam := ↥A.compatible

def member (e : A.E) : A.Fam →ₗ[ℂ] A.Test e :=
  (LinearMap.proj e).comp A.compatible.subtype

/-- Separate transfer on each coordinate, with a symmetric representative. -/
def HasTransfers : Prop :=
  ∀ e, LinearMap.range (A.transfer e) ≤ LinearMap.range (A.imageAt e)

/-- Finiteness concerns nonzero stable images, before choosing representatives. -/
def FiniteImages : Prop :=
  ∀ f : D.space, Set.Finite {e | A.transfer e f ≠ 0}

/-- The reverse range inclusion at one coordinate, needed for a simple datum. -/
def Lifts (e : A.E) : Prop :=
  LinearMap.range (A.imageAt e) ≤ LinearMap.range (A.transfer e)

end FamilySystem

/-- Reduction of the embedding assertion for the ordinary and companion members
of a family to simultaneous finiteness and the simple-coordinate range inclusion. -/
def FamilyProjectionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    (A : FamilySystem.{u,i,r} D L a), A.HasTransfers → A.FiniteImages →
    (∀ f : D.space, ∃ X : A.Fam, A.Matches f X.val) ∧
    ∀ e : A.E, (Function.Surjective (A.member e) ↔ A.Lifts e) ∧
      ∀ {C : ComponentTerms.{s,h}} (B : SpectralSide.{s,h,m,j} C)
        (b : B.Fam ≃ A.Fam) (c : C.H ≃ A.Test e),
        (∀ X, c (B.member X) = A.member e (b X)) → (B.Embeds ↔ A.Lifts e)

end Langlands.Stabilization.Global
