import Langlands.Endoscopy.CoTempered.FullAction
import Langlands.Representation.Classification.JuxtaposedJacquetImage
import Langlands.Representation.Smooth.Admissibility.Extension
import Langlands.Representation.Smooth.FiniteLengthGrothendieckIso

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u v w i g r o a l

namespace FullAction
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {J : B.Duality} {H H' : B.C.G}
    (A : FullAction (B.Y.group H) (J.dual H)) (e : H' = H)

private theorem alongAdditive : (along (J := J) A e).Additive := by
  subst H'
  unfold along
  infer_instance

private theorem alongModel (π : B.S.Irr H') :
    Nonempty ((along (J := J) A e).obj ⟨(B.Y.group H').model π, LocalGroup.ConnectedSystem.length π⟩ ≅
      (B.Y.group H).model (J.dual H (e ▸ π))) := by
  subst H'
  exact A.models π

private theorem imageOfRange {G Z : Type g} [Group G] [TopologicalSpace G]
    [Group Z] [TopologicalSpace Z] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ G V} (s : IsSmooth σ)
    (F : (SmoothRep.finiteLengthProperty.{g,r} G).FullSubcategory ⥤ SmoothRep.{0,g,r} ℂ Z)
    (U : SmoothRep.{0,g,r} ℂ G) (hU : U.HasFiniteLength)
    (P : SmoothRep.{0,g,r} ℂ Z) (hP : Nonempty (F.obj ⟨U, hU⟩ ≅ P))
    (i : U.representation.IntertwiningMap σ) (hi : Function.Injective i) :
    let V' := SmoothRep.of _ (isSmooth_subrepresentation s i.range)
    ∃ m : V'.HasFiniteLength, Nonempty ((F.obj ⟨V', m⟩).representation.Equiv P.representation) := by
  let V' := SmoothRep.of _ (isSmooth_subrepresentation s i.range)
  let a : U ≅ V' :=
    SmoothRep.mkIso (Langlands.Classification.JuxtaposedShuffle.rangeEquivOfInjective i hi)
  let m := SmoothRep.hasFiniteLength_of_iso a hU
  let b : (⟨U, hU⟩ : (SmoothRep.finiteLengthProperty G).FullSubcategory) ≅ ⟨V', m⟩ :=
    ObjectProperty.isoMk _ a
  exact ⟨m, ⟨SmoothRep.equivOfIso (F.mapIso b.symm ≪≫ hP.some)⟩⟩

end FullAction

open FullAction

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem fullAction : FullActionStatement.{u,v,w,i,g,r,o,a,l} := by
  intro W _ _ K B T F x X J p Y q R h A e₀ induce N S d
  let e := B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm)
  let D := along (J := J) A e
  let L := B.group X.swap.original
  let c := (B.packet q.residual).toSupport d
  let U := fun b => L.model (N.label c.val b)
  let P := fun b => (B.group x).model ((X.packet J).label (N.matchOcc ⟨d,b⟩))
  obtain ⟨s, m, ⟨a⟩⟩ := induce d
  have part (b : N.Summand c.val) :
      let V' := SmoothRep.of _ (isSmooth_subrepresentation s ((S c).inc b).range)
      ∃ l : V'.HasFiniteLength, Nonempty ((D.obj ⟨V', l⟩).representation.Equiv (P b).representation) := by
    refine imageOfRange s D (U b) (LocalGroup.ConnectedSystem.length _) (P b) ?_
      ((S c).inc b) (Function.LeftInverse.injective ((S c).retract b))
    have j := alongModel (J := J) A e ((B.packet X.swap.original).label (N.matchOcc ⟨d,b⟩))
    change Nonempty (D.obj ⟨L.model ((B.packet X.swap.original).label (N.matchOcc ⟨d,b⟩)),
      LocalGroup.ConnectedSystem.length _⟩ ≅ P b) at j
    rw [N.preserves] at j
    exact j
  choose len iso using part
  exact ⟨{
    Q := SmoothRep.finiteLengthProperty L.X
    smooth := s
    mem := m
    partSmooth := fun b => isSmooth_subrepresentation s ((S c).inc b).range
    partMem := len
    F := D
    additive := alongAdditive (J := J) A e
    total := a
    part := fun b => (iso b).some
  }⟩

end Langlands.Endoscopy.CoTempered
