import Langlands.Endoscopy.CoTempered.StarMixedAction

/-! # Transferring the mixed action to the binary induction -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u g r i o t v k a

private theorem change_model {m n : StarMember.{g,r,i,o}}
    {I : Inducing.{g,r} m.group.X} {J : Inducing.{g,r} n.group.X}
    {A : I.act.IntertwiningMap I.act} {B : J.act.IntertwiningMap J.act}
    (e : m = n) (f : HEq I J) (h : HEq A B) (c : ℂ)
    (act : ∀ ι : n.rep.representation.IntertwiningMap J.act, ∀ v, B (ι v) = c • ι v) :
    ∀ ι : m.rep.representation.IntertwiningMap I.act, ∀ v, A (ι v) = c • ι v := by
  subst n
  cases eq_of_heq f
  cases eq_of_heq h
  exact act

private theorem transfer_action {G : Type*} [Group G] {U V W : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G U} {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (A : ρ.IntertwiningMap ρ) (B : σ.IntertwiningMap σ) (F : ρ.Equiv σ)
    (comm : ∀ x, B (F x) = F (A x)) (c : ℂ)
    (act : ∀ ι : π.IntertwiningMap ρ, ∀ v, A (ι v) = c • ι v) :
    ∀ ι : π.IntertwiningMap σ, ∀ v, B (ι v) = c • ι v := by
  intro ι v
  have h : A (F.symm (ι v)) = c • F.symm (ι v) :=
    act (F.symm.toIntertwiningMap.comp ι) v
  calc
    B (ι v) = B (F (F.symm (ι v))) := by rw [F.apply_symm_apply]
    _ = F (A (F.symm (ι v))) := comm _
    _ = c • ι v := by rw [h, map_smul, F.apply_symm_apply]

theorem starMixedAction : StarMixedActionStatement.{u,g,r,i,o,t,v,k,a} := by
  intro one summ V _ _ K B D R x p N y X T M atY act
  have hm : X.ambient = StarMember.ofKey B x (N.matchOcc y) := by
    rw [T.ambient, atY.ambient]
  have hs := (summ R p).1 T
  rw [atY.ambient] at hs
  unfold StarMaps.Acts
  rw [hs]
  refine change_model hm atY.induction atY.paired _ ?_ X.incl
  let c := (B.packet p.residual).toSupport y.1
  change ∀ ι : ((B.group x).model ((B.packet x).label (N.matchOcc y))).representation.IntertwiningMap
      ((R.blockModel p T.one T.j).ind (R.blockRep p T.j c)), ∀ v,
    (R.blockOp p T.one T.j p.flipAll c).selfMap (ι v) =
      B.sign x (N.matchOcc y) (p.component p.flipAll) • ι v
  rw [N.preserves y]
  exact transfer_action _ _ (R.blockInd p T.one T.j c)
    (one R p T.one T.j p.flipAll c).2.2 _ (act p.flipAll y)

end Langlands.Endoscopy.CoTempered
