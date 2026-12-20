import Langlands.GroupScheme.Loop.TransportStabilizer
import Langlands.GroupScheme.Loop.SpringerComparison
import Langlands.GroupScheme.Loop.AdjointSpringer

/-! # Local symmetry of section fibres under Lie transport -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u

namespace Langlands.GroupScheme.Loop

open ActionStabilizer SpringerDatum

variable {S : Scheme.{u}} {G : GroupScheme S} {V C : Over S}
  (b : SchemeAction G V) (χ : V ⟶ C) (ε : C ⟶ V) (U : V.left.Opens)

/-- Data for the local Picard action from a section of an invariant morphism. -/
structure SectionSymmetry where
  invariant : b.hom ≫ χ = snd G.X V ≫ χ
  section_comp : ε ≫ χ = 𝟙 C
  regular : Set.range ε.left ⊆ U
  hom : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b
  extension : IsSectionExtension b χ ε U hom
  equivariant : IsEquivariantExtension b χ ε hom
  affine : IsAffineHom (fibreGroup b ε).X.hom
  smooth : Smooth (fibreGroup b ε).X.hom
  comm : IsCommMonObj (fibreGroup b ε).X
  affineGroup : IsAffineHom G.X.hom
  smoothGroup : Smooth G.X.hom
  separated : IsSeparated V.hom
  separatedBase : IsSeparated C.hom

namespace SectionSymmetry

variable {b χ ε U} (s : SectionSymmetry b χ ε U)
  {k : CommRingCat.{u}} {r : Spec (CommRingCat.of (PowerSeries k)) ⟶ S}
  (a : Over.mk r ⟶ C)

/-- Evaluate the comparison at the given parameter over a power series ring. -/
def family : (specialize b r (a ≫ ε) U).CentralizerFamily ((baseChange a.left).obj (fibreGroup b ε))
    ((Over.pullback r).map χ) :=
  comparison b χ ε s.invariant s.section_comp s.hom s.equivariant a U

theorem stabilizer : @FppfTorsor.IsOrbitStabilizer _ _ _ _ (specialize b r (a ≫ ε) U).action
    (s.family a).hom (specialize b r (a ≫ ε) U).gamma :=
  comparison_stabilizer b χ ε s.invariant s.section_comp s.hom s.equivariant a U
    s.extension s.regular

include s

private theorem comm_at : IsCommMonObj ((baseChange a.left).obj (fibreGroup b ε)).X := by
  have := s.comm
  change IsCommMonObj ((Over.pullback a.left).obj (fibreGroup b ε).X)
  infer_instance

private theorem affine_at : IsAffineHom ((baseChange a.left).obj (fibreGroup b ε)).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ s.affine

private theorem smooth_at : Smooth ((baseChange a.left).obj (fibreGroup b ε)).X.hom := by
  have := s.smooth
  change Smooth (pullback.snd (fibreGroup b ε).X.hom a.left)
  infer_instance

private theorem affine_group (r : Spec (CommRingCat.of (PowerSeries k)) ⟶ S) :
    IsAffineHom ((baseChange r).obj G).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ s.affineGroup

private theorem separated_at : IsSeparated (specialize b r (a ≫ ε) U).V.hom := by
  have := s.separated
  change IsSeparated (pullback.snd V.hom r)
  infer_instance

private theorem separated_base (r : Spec (CommRingCat.of (PowerSeries k)) ⟶ S) :
    IsSeparated ((Over.pullback r).obj C).hom := by
  have := s.separatedBase
  change IsSeparated (pullback.snd C.hom r)
  infer_instance

omit s

/-- The local Picard functor of the section stabilizer. -/
abbrev picard : CommAlgCat.{u} k ⥤ CommGrpCat.{u+1} :=
  letI := s.comm_at a
  letI := s.affine_at a
  letI := s.smooth_at a
  Picard.functorOfTwists FppfTorsor.twistedTorsorStatement ((baseChange a.left).obj (fibreGroup b ε))

/-- Twisting on the affine Springer fibre at the section. -/
def action : Picard.FunctorAction (s.picard a) (specialize b r (a ≫ ε) U).fibre.toFunctor :=
  letI := s.comm_at a
  letI := s.affine_at a
  letI := s.smooth_at a
  letI := s.affine_group r
  letI := s.separated_at a
  letI := s.separated_base r
  (s.family a).functorAction Set.univ

variable {T : Over S} {c d : T ⟶ C} {L : @LieChart S G V b}

/-- Lie transport gives an equivariant isomorphism for each disc mapping
to the parameter test. -/
def actionIso (hL : L.SelfCentralizing) (t : LieTransport b ε L c d) (i : Over.mk r ⟶ T) :
    Picard.ActionIso (s.action (i ≫ c)) (s.action (i ≫ d)) := by
  letI := b
  have := s.comm
  have := s.comm_at (i ≫ c)
  have := s.comm_at (i ≫ d)
  have := s.affine_at (i ≫ c)
  have := s.affine_at (i ≫ d)
  have := s.smooth_at (i ≫ c)
  have := s.smooth_at (i ≫ d)
  have := s.affine_group r
  have := s.separated_at (i ≫ c)
  have := s.separated_at (i ≫ d)
  have := s.separated_base r
  have := s.smoothGroup
  have : Smooth ((baseChange r).obj G).X.hom := by
    change Smooth (pullback.snd G.X.hom r)
    infer_instance
  let e := t.conjugates_over i hL (s.stabilizer (i ≫ c)) (s.stabilizer (i ≫ d))
  let adj (a : Over.mk r ⟶ C) : (specialize b r (a ≫ ε) U).Adjoint :=
    ⟨L.pullback r, hL.pullback r⟩
  exact (adj (i ≫ c)).actionIso (s.family (i ≫ c)) (s.family (i ≫ d)) (adj (i ≫ d))
    (s.stabilizer _) (s.stabilizer _) e.choose_spec

end SectionSymmetry
end Langlands.GroupScheme.Loop
