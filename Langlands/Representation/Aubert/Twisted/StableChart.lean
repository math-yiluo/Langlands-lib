import Langlands.Representation.Aubert.Twisted.StableInduction
import Langlands.Representation.Aubert.Twisted.LeviTransport
import Langlands.Representation.Aubert.General.CuspidalRemainderTransport

/-! # Outside action on induction in connected group coordinates -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
universe u v
open CategoryTheory

namespace Langlands.Aubert.Twisted.IndexTwo
open General General.FaceStage GroupTransport Langlands.Induction

variable {G X : Type u} [Group G] [Group X] [TopologicalSpace G] [TopologicalSpace X]

section
variable {H : Subgroup G} (D : IndexTwo H) (e : X ≃ₜ* H)

/-- Restriction to the connected subgroup expressed in the coordinates `e`. -/
abbrev chartRestriction : SmoothRep.{0,u,v} ℂ G ⥤ SmoothRep.{0,u,v} ℂ X :=
  SmoothRep.restrictSubgroupFunctor H ⋙ SmoothRep.pullbackFunctor e

/-- The outside operator viewed as a transport in connected coordinates. -/
def chartTransport (θ : X ≃ₜ* X) (hθ : ∀ x, e (θ x) = D.conjugation (e x))
    (A : SmoothRep.{0,u,v} ℂ G) : Transport θ ((chartRestriction e).obj A) ((chartRestriction e).obj A) where
  lin := A.representation D.ε
  comm x v := by
    change A.representation D.ε (A.representation (e x) v) =
      A.representation (e (θ x)) (A.representation D.ε v)
    rw [hθ]
    exact D.restrict_epsilon A.representation _ _

end

namespace Parabolic

variable {K : OpenSubgroup G} (D : IndexTwo K.toSubgroup) {M : Subgroup G}
    (R : Parabolic K M) (hε : D.ε ∈ M)
    {B : Type u} [Group B] [TopologicalSpace B]
    {P L U : Subgroup X} (d : IsSemidirectDecomposition P L U) (hc : IsClosed (U : Set X))
    (e : X ≃ₜ* K.toSubgroup) (b : B ≃ₜ* L)
    (hp : ∀ x, x ∈ P ↔ e x ∈ R.P.subgroupOf K.toSubgroup)
    (hm : ∀ x, x ∈ L ↔ e x ∈ M.subgroupOf K.toSubgroup)
    (hu : ∀ x, x ∈ U ↔ e x ∈ R.U.subgroupOf K.toSubgroup)

/-- Connected Levi coordinates inside the full Levi. -/
abbrev chartLevi : B ≃ₜ* (K.toSubgroup.subgroupOf M) :=
  (b.trans (subgroupEquiv e hm)).trans (leviIntersection K.toSubgroup M)

local notation "c" => chartLevi e b hm

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    [LocallyCompactSpace X] [NonarchimedeanGroup X]
    (A : SmoothRep.{0,u,max u v} ℂ M)

/-- Restrict the full induction and convert both groups to the given coordinates. -/
def stableChartIso : (chartRestriction e).obj (R.ind A) ≅
    (coarseInduction.{u,v} d hc b).obj ((chartRestriction c).obj A) := by
  let W := SmoothRep.pullback (leviIntersection K.toSubgroup M)
    (SmoothRep.restrictSubgroup (K.toSubgroup.subgroupOf M) A)
  let Y := SmoothRep.pullback (subgroupEquiv e hm) W
  exact (SmoothRep.pullbackFunctor e).mapIso (R.stableIso D hε A) ≪≫
    inductionIsoApp R.dec₀ d e hp hm hu (R.closed.preimage continuous_subtype_val) hc W ≪≫
    (normalizedInductionFunctor.{u,max u v} d hc).mapIso ((SmoothRep.pullbackEquivalence b).unitIso.app Y)

local notation "j" => R.stableChartIso D hε d hc e b hp hm hu

theorem stableChartIso_eval (f : R.ind A) (x : X) :
    coarseEval.{u,v} d hc b ((chartRestriction c).obj A) (SmoothRep.hom (j A).hom f) x =
      eval R.P (inducingRepresentation R.dec R.closed A) f (e x) :=
  R.stableIso_eval D hε A f (e x)

/-- Naturality in the original full Levi map, on connected restrictions. -/
theorem stableChartIso_natural {A A' : SmoothRep.{0,u,max u v} ℂ M} (a : A ⟶ A') :
    (chartRestriction e).map (R.indMap a) ≫ (j A').hom =
      (j A).hom ≫ (coarseInduction.{u,v} d hc b).map ((chartRestriction c).map a) := by
  ext f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change coarseEval.{u,v} d hc b ((chartRestriction c).obj A')
      (SmoothRep.hom (j A').hom (SmoothRep.hom (R.indMap a) f)) x =
    SmoothRep.hom a (coarseEval.{u,v} d hc b ((chartRestriction c).obj A)
      (SmoothRep.hom (j A).hom f) x)
  erw [R.stableChartIso_eval, R.stableChartIso_eval]
  rfl

variable {θ : X ≃ₜ* X} {σ : B ≃ₜ* B} (V : LeviCompatibility P U b θ σ)
  (hθ : ∀ x, e (θ x) = D.conjugation (e x))
  (hσ : ∀ y, chartLevi e b hm (σ y) = (D.levi M hε).conjugation (chartLevi e b hm y))

/-- In connected coordinates the component operator on full induction is
induced from the actual component operator of the full Levi representation. -/
theorem stableChartIso_component (f : R.ind A) :
    (V.induce.{u,v} d hc ((D.levi M hε).chartTransport c σ hσ A)).lin
      (SmoothRep.hom (j A).hom f) =
    SmoothRep.hom (j A).hom ((D.chartTransport e θ hθ (R.ind A)).lin f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have h : e (θ.symm x) = D.conjugation (e x) := by
    rw [← D.conjugation_conjugation (e (θ.symm x)), ← hθ, θ.apply_symm_apply]
  change coarseEval.{u,v} d hc b ((chartRestriction c).obj A)
      ((V.induce.{u,v} d hc ((D.levi M hε).chartTransport c σ hσ A)).lin (SmoothRep.hom (j A).hom f)) x =
    coarseEval.{u,v} d hc b ((chartRestriction c).obj A)
      (SmoothRep.hom (j A).hom ((R.ind A).representation D.ε f)) x
  rw [V.induce_eval]
  erw [R.stableChartIso_eval, R.stableChartIso_eval, h]
  have he := R.stableIso_epsilon D hε A f (e x)
  erw [R.stableIso_eval, R.stableIso_eval] at he
  exact he.symm

end Parabolic
end Langlands.Aubert.Twisted.IndexTwo
