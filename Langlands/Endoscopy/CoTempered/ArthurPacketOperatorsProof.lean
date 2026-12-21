import Langlands.Endoscopy.CoTempered.ArthurPacketOperators
import Langlands.Endoscopy.CoTempered.ArthurLiftsProof
import Langlands.Endoscopy.CoTempered.ArthurSectionProof
import Langlands.Endoscopy.GenericIntertwining.NormalizedIdentityOnProof
import Langlands.Endoscopy.GenericIntertwining.NormalizedProductOnProof

/-! # Transport of the Arthur operator laws to packet sections -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

open GenericIntertwining Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o a d f l j

section Transport

variable {G M : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [Group M] [TopologicalSpace M]
    {A : ParabolicModel G M} {V : Type r} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ M V} {Ω : Type j} [Monoid Ω] {lifts : Ω → A.Lift}
    {N : ∀ w, (A.ind π).IntertwiningMap (A.ind (π.comp (lifts w).act.symm.toMonoidHom))}
    (Z : A.GenericRealization π lifts N)
    (H : ArthurOperatorData.{g,r,d,f,l,j} (Z.model.rep π) Z.lift Z.scalar Z.family)

include H

private theorem packet_unit (f) (g : G) : (N 1 f).1.1 g = f.1.1 g := by
  obtain ⟨h1, hκ, _⟩ := arthurLifts H.lifts
  have hN := Z.normalized_eq 1 f g
  rw [hκ] at hN
  exact (hN.trans (normalizedIdentityOn (Z.lift 1) (Z.model.rep π) (Z.family _) h1 H.identity
    (Z.model.toD (Z.model.rep_levi π) f) g)).trans (Z.model.toD_eval _ f g)

private theorem packet_composes (w w' : Ω) (f) (g : G) :
    (N (w * w') f).1.1 g = (Z.translateOp w w' (N w' f)).1.1 g := by
  obtain ⟨q, _, hc⟩ := (arthurLifts H.lifts).2.2 w' w
  have hprod := normalizedProductOn q (Z.model.rep π) (Z.family (Z.model.rep π))
    (Z.family ((Z.lift w').act (Z.model.rep π))) (Z.scalar w') (Z.scalar w)
    (Z.scalar (w * w')) (H.product w' w) (H.conjugate w' w q.transports_pullback) hc
  have hstep : Z.model.toD (Z.act_levi w' (Z.model.rep_levi π)) (N w' f) =
      (Z.lift w').normalizedOperator (Z.model.rep π) (Z.family (Z.model.rep π)) (Z.scalar w')
        (Z.model.toD (Z.model.rep_levi π) f) :=
    Z.model.sections_ext fun y => Z.normalized_eq w' f y
  refine (Z.normalized_eq (w * w') f g).trans ?_
  refine (congrArg (fun T => Z.model.D.eval _ (T (Z.model.toD (Z.model.rep_levi π) f)) g)
    hprod).trans ?_
  refine Eq.trans ?_ (Z.translateOp_apply w w' (N w' f) g).symm
  exact congrArg (fun s => Z.model.D.eval _ ((Z.lift w).normalizedOperator
    ((Z.lift w').act (Z.model.rep π)) (Z.family _) (Z.scalar w) s) g) hstep.symm

private theorem packet_natural (w w' : Ω)
    (e : Representation.Equiv (π.comp (lifts w').act.symm.toMonoidHom) π) (f) (g : G) :
    (N w (ParabolicModel.inflate e.toIntertwiningMap f)).1.1 g =
      e ((Z.translateOp w w' f).1.1 g) := by
  have hσ := Z.act_levi w' (Z.model.rep_levi π)
  let eD : Representation.Equiv ((Z.lift w').act (Z.model.rep π)) (Z.model.rep π) :=
    Representation.Equiv.mk e.toLinearEquiv (fun n => by
      have hn : (Z.lift w').act (Z.model.rep π) n =
          (π.comp (lifts w').act.symm.toMonoidHom) (Z.model.levi.symm n) := by
        have h := hσ (Z.model.levi.symm n)
        rwa [MulEquiv.apply_symm_apply] at h
      rw [hn]
      exact e.isIntertwining' (Z.model.levi.symm n))
  have hsec : Z.model.toD (Z.model.rep_levi π) (ParabolicModel.inflate e.toIntertwiningMap f) =
      Z.model.D.toLevi.toParabolic.map eD (Z.model.toD hσ f) :=
    Z.model.sections_ext fun y => rfl
  have hnat := arthurSectionNaturality (H.line w) eD (Z.family _) (Z.family _) H.closed
    H.smooth (H.regular w) (H.translated w' w) (Z.model.toD hσ f) ((Z.lift w).rep⁻¹ * g)
  refine (Z.normalized_eq w _ g).trans ?_
  refine (Z.normalizedOperator_eval (Z.lift w) (Z.model.rep π) (Z.family _) (Z.scalar w) _ g).trans ?_
  refine (congrArg (fun s => Z.scalar w • (Z.lift w).pullback.toParabolic.eval (Z.model.rep π)
    (Z.family (Z.model.rep π) Z.model.D.toLevi (Z.lift w).pullback s) ((Z.lift w).rep⁻¹ * g))
    hsec).trans ?_
  refine (congrArg (Z.scalar w • ·) hnat).trans ?_
  exact (e.toLinearEquiv.map_smul _ _).symm

end Transport

/-- The witnesses are the translated operators given by the same realization
of the packet lifts and the same Arthur normalization. -/
theorem arthurPacketRealized
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {R : D.Operators} {x : Key K} [NonarchimedeanGroup (B.group x).X]
    {p : B.Presentation x} {c : p.Class} (Z : R.GenericRealization p c)
    (H : ArthurOperatorData.{g,r,d,f,l,0} (Z.model.rep (R.linear.inducing p c))
      Z.lift Z.scalar Z.family) :
    R.NormalizedUnit p c ∧
      (PacketTable.Transfers.Operators.GenericRealization.translates Z).Natural ∧
      (PacketTable.Transfers.Operators.GenericRealization.translates Z).Composes :=
  ⟨packet_unit Z H, packet_natural Z H, packet_composes Z H⟩

/-- Unpaired operator laws for all the inducing classes, and their use with
the independent extension law in a co-tempered presentation. -/
theorem arthurPacketOperators : ArthurPacketOperatorsStatement.{u,v,w,i,g,r,o,a,d,f,l} := by
  intro W _ _ K B D R x _ p Z _ H
  have result (c : p.Class) : R.NormalizedUnit p c ∧ ∃ T : R.Translates p c,
      T.Natural ∧ T.Composes := by
    obtain ⟨hu, hn, hc⟩ := arthurPacketRealized (Z c) (H c)
    exact ⟨hu, PacketTable.Transfers.Operators.GenericRealization.translates (Z c), hn, hc⟩
  exact ⟨result, fun he c => ⟨(result c).1, (result c).2, he c⟩⟩

end Langlands.Endoscopy.CoTempered
