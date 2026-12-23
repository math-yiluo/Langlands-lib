import Langlands.Representation.Aubert.Twisted.LeviTransport
import Langlands.Representation.Aubert.General.NormalizedFrobeniusAdjunction
import Langlands.Representation.Aubert.General.CuspidalRemainderTransport

/-! # Component transport in normalized Frobenius reciprocity -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
open CategoryTheory
universe uG uV

namespace Langlands.Aubert.Twisted
open General General.FaceStage

variable {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {P M U : Subgroup G} (d : IsSemidirectDecomposition P M U) (hu : IsClosed (U : Set G))
  (b : B ≃ₜ* M) (hδ : IsUnimodularModulus U hu)

/-- Normalized Frobenius reciprocity with both functors expressed in the
same Levi coordinates. -/
def coarseAdjunction :
    coarseJacquet.{uG,max uG uV} d hu b ⊣ coarseInduction.{uG,uV} d hu b :=
  (FrobeniusAdjunction.normalizedFrobeniusAdjunction.{uG,uV} d hu hδ).comp
    (SmoothRep.pullbackEquivalence.{uG,uG,max uG uV} b).toAdjunction

variable {X X' : SmoothRep.{0,uG,max uG uV} ℂ G} {Y Y' : SmoothRep.{0,uG,max uG uV} ℂ B}

theorem coarseAdjunction_eval (f : (coarseJacquet d hu b).obj X ⟶ Y) (x : X) (g : G) :
    coarseEval.{uG,uV} d hu b Y
      (SmoothRep.hom ((coarseAdjunction.{uG,uV} d hu b hδ).homEquiv X Y f) x) g =
      SmoothRep.hom f (Jacquet.Localization.mk X.representation U 1 (X.representation g x)) := rfl

theorem coarseAdjunction_counit_mk (y : (coarseInduction.{uG,uV} d hu b).obj Y) :
    SmoothRep.hom ((coarseAdjunction.{uG,uV} d hu b hδ).counit.app Y)
        (Jacquet.Localization.mk ((coarseInduction.{uG,uV} d hu b).obj Y).representation U 1 y) =
      coarseEval.{uG,uV} d hu b Y y 1 := rfl

namespace LeviCompatibility
variable {b} {θ : G ≃ₜ* G} {σ : B ≃ₜ* B} (R : LeviCompatibility P U b θ σ)

/-- The counit in Levi coordinates commutes with the component transports. -/
theorem counit (T : Transport σ Y Y')
    (v : (coarseJacquet d hu b).obj ((coarseInduction.{uG,uV} d hu b).obj Y)) :
    T.lin (SmoothRep.hom ((coarseAdjunction.{uG,uV} d hu b hδ).counit.app Y) v) =
      SmoothRep.hom ((coarseAdjunction.{uG,uV} d hu b hδ).counit.app Y')
        ((R.restrict d hu (R.induce.{uG,uV} d hu T)).lin v) := by
  obtain ⟨y, rfl⟩ := Jacquet.Localization.mk_surjective
    ((coarseInduction.{uG,uV} d hu b).obj Y).representation U 1 v
  rw [R.restrict_mk, coarseAdjunction_counit_mk, coarseAdjunction_counit_mk,
      R.induce_eval, map_one]

/-- A signed square on Jacquet restriction gives a square with the same scalar
on the induced representation under Frobenius reciprocity. -/
theorem transpose (S : Transport θ X X') (T : Transport σ Y Y')
    (f : (coarseJacquet d hu b).obj X ⟶ Y) (f' : (coarseJacquet d hu b).obj X' ⟶ Y')
    (z : ℂ) (hf : ∀ v, T.lin (SmoothRep.hom f v) =
      z • SmoothRep.hom f' ((R.restrict d hu S).lin v)) (x : X) :
    (R.induce.{uG,uV} d hu T).lin
      (SmoothRep.hom ((coarseAdjunction.{uG,uV} d hu b hδ).homEquiv X Y f) x) =
    z • SmoothRep.hom ((coarseAdjunction.{uG,uV} d hu b hδ).homEquiv X' Y' f') (S.lin x) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change coarseEval.{uG,uV} d hu b Y' ((R.induce.{uG,uV} d hu T).lin
    (SmoothRep.hom ((coarseAdjunction.{uG,uV} d hu b hδ).homEquiv X Y f) x)) g =
    z • coarseEval.{uG,uV} d hu b Y'
      (SmoothRep.hom ((coarseAdjunction.{uG,uV} d hu b hδ).homEquiv X' Y' f') (S.lin x)) g
  rw [R.induce_eval, coarseAdjunction_eval, coarseAdjunction_eval, hf, R.restrict_mk,
      S.comm, θ.apply_symm_apply]

end LeviCompatibility
end Langlands.Aubert.Twisted
