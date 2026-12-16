import Langlands.GroupScheme.Loop.PicardAction
import Langlands.GroupScheme.Loop.Springer

/-! # Descent of the Springer section under the Picard action -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.SpringerDatum

open FppfTorsor TwistBaseChange

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {D : SpringerDatum G} {x : Framed G A} {θ : J ⟶ G}

/-- Pointwise stabilizer condition on the reference section. -/
def Fixes (D : SpringerDatum G) (θ : J ⟶ G) : Prop :=
  ∀ {W : Over (Spec (CommRingCat.of (PowerSeries k)))} (j : W ⟶ J.X),
    (j ≫ θ.hom.hom) • (toUnit W ≫ D.gamma) = toUnit W ≫ D.gamma

/-- Every torsor with a Springer section admits the indicated integral action. -/
def Extends (D : SpringerDatum G) (θ : J ⟶ G) : Prop :=
  ∀ {A : CommAlgCat.{u} k} (x : Framed G A), D.Sections x → Nonempty (x.IntegralAction θ)

namespace Sections

local instance pulledAction {S T : Scheme.{u}} {H : GroupScheme S}
    {b : T ⟶ S} {Y : Over S} [ModObj H.X Y] :
    ModObj ((baseChange b).obj H).X ((Over.pullback b).obj Y) :=
  TwistBaseChange.action b H Y

variable (s : D.Sections x) (a : Framed.IntegralAction θ x)

private theorem fixed_at_frame (hf : D.Fixes θ)
    {W : Over (discSpec A).left} (h : W ⟶ (discGroup J A).X)
    (t : W ⟶ Over.mk (puncture A).left) :
    a.action.act h (t ≫ x.frame) ≫ s.val.hom = (t ≫ x.frame) ≫ s.val.hom := by
  rw [a.frame, s.val.equivariant, inv_smul_eq_iff]
  symm
  apply (point (discSpec A).hom D.V W).injective
  have e : point (discSpec A).hom D.V W ((t ≫ x.frame) ≫ s.val.hom) =
      toUnit _ ≫ D.gamma := by
    change SectionMap.value s.val (t ≫ x.frame) = _
    rw [SectionMap.value_comp, s.property, comp_toUnit_assoc]
  erw [point_smul (discSpec A).hom G D.V, point_map (discSpec A).hom θ.hom.hom, e]
  exact hf _

variable [Flat J.X.hom] [IsSeparated D.V.hom] (hf : D.Fixes θ)

include hf in
theorem fixed {W : Over (discSpec A).left} (h : W ⟶ (discGroup J A).X) (r : W ⟶ x.P.X) :
    a.action.act h r ≫ s.val.hom = r ≫ s.val.hom := by
  let Y := (Over.pullback (discSpec A).hom).obj D.V
  have : IsSeparated Y.hom :=
    inferInstanceAs (IsSeparated (pullback.snd D.V.hom (discSpec A).hom))
  exact x.ext_with_parameter (B := (discGroup J A).X) (Y := Y)
    (fun j p => a.action.act j p ≫ s.val.hom)
    (fun _ p => p ≫ s.val.hom)
    (by intro Z U t j p; rw [← Category.assoc, SchemeAction.naturality])
    (by intro Z U t j p; rw [Category.assoc])
    (by intro Z j g p; rw [a.commute, s.val.equivariant])
    (by intro Z j g p; rw [s.val.equivariant])
    (s.fixed_at_frame a hf) h r

variable (p : Framed J A) (E : a.Twist p)

/-- The section on the twisted torsor induced by the original section. -/
def twist : D.Sections (a.twist p E) := by
  letI := a.action
  refine ⟨E.descend s.val (s.fixed a hf), ?_⟩
  exact (congrArg (point (discSpec A).hom D.V _)
    (E.lift_descend s.val (s.fixed a hf) p.frame x.frame)).trans s.property

theorem projection_twist :
    letI := a.action
    E.q.left ≫ SectionMap.projection (s.twist a hf p E).val =
      (snd p.P.X x.P.X).left ≫ SectionMap.projection s.val := by
  let := a.action
  have e := congrArg CommaMorphism.left (E.q_descend s.val (s.fixed a hf))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun u => u ≫ pullback.fst D.V.hom (discSpec A).hom) e).trans
    (Category.assoc _ _ _))

theorem LiesIn.twist {U : Set D.V.left} (hs : s.LiesIn U) :
    (s.twist a hf p E).LiesIn U := by
  let := a.action
  intro y
  obtain ⟨z, rfl⟩ := E.isTwist.fppf.2.2.surj y
  change (E.q.left ≫ SectionMap.projection (s.twist a hf p E).val) z ∈ U
  rw [s.projection_twist a hf p E, Scheme.Hom.comp_apply]
  exact hs _

end Sections

variable [Flat J.X.hom] [IsSeparated D.V.hom]

theorem stable (hf : D.Fixes θ) (he : D.Extends θ) (U : Set D.V.left) (A : CommAlgCat.{u} k) :
    Picard.Stable θ ((D.locus U).obj A) := by
  intro x hx
  obtain ⟨s, hs⟩ := (D.mem_locus_iff U x).mp hx
  obtain ⟨a⟩ := he x s
  refine ⟨a, fun p E => (D.mem_locus_iff U _).mpr ⟨s.twist a hf p E, ?_⟩⟩
  exact Sections.LiesIn.twist s a hf p E hs

variable [IsCommMonObj J.X] [IsAffineHom J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  [IsAffineHom G.X.hom]

/-- Twisting action on the Springer fibre. -/
@[instance_reducible]
def picardAction (ht : TwistedTorsorStatement.{u}) (hf : D.Fixes θ) (he : D.Extends θ)
    (A : CommAlgCat.{u} k) :
    letI := Picard.commGroup ht J A
    MulAction (Grassmannian J A) (D.fibre.toFunctor.obj A) :=
  Picard.mulAction ht (stable hf he Set.univ A)

/-- Twisting action on the regular part. -/
@[instance_reducible]
def regularAction (ht : TwistedTorsorStatement.{u}) (hf : D.Fixes θ) (he : D.Extends θ)
    (A : CommAlgCat.{u} k) :
    letI := Picard.commGroup ht J A
    MulAction (Grassmannian J A) (D.regularPart.toFunctor.obj A) :=
  Picard.mulAction ht (stable hf he D.regular A)

end Langlands.GroupScheme.Loop.SpringerDatum
