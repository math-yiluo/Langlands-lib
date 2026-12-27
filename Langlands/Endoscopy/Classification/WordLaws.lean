import Langlands.Endoscopy.Classification.WordInduction
import Langlands.Endoscopy.Classification.LeviSignedTraceProof

/-! # Action laws from residual extensions and product identities -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet Presentation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} {p : B.Presentation x}

/-- The pairing normalization on the inducing representation at the identity Weyl element. -/
def ResidualExtension (R : D.Operators) (p : B.Presentation x) : Prop :=
  ∀ (k : (B.packet p.residual).Occ) (b : (B.P p.residual).family.Full) v,
    (R.extension p 1 b ((B.packet p.residual).toSupport k)).toLinearEquiv v =
      (B.packet p.residual).pairing k b • v

namespace ResidualExtension
variable (h : R.ResidualExtension p)
include h

theorem laws (unit : ∀ c, R.NormalizedUnit p c)
    (tr : ∀ c, ∃ T : R.Translates p c, T.Natural ∧ T.Composes)
    (mul : ∀ c, R.ExtensionMultiplicative p c) : R.ActionLaws p := by
  refine ⟨unit,tr,mul,?_⟩
  intro j s v
  let c := (B.packet p.residual).toSupport j
  let b := (B.P p.residual).family.centralRelations.mkQ s
  apply space_ext
  intro g
  change (R.extension p 1 b c).toLinearEquiv ((R.normalized p 1 c v).1.1 g) =
    (B.packet p.residual).pairing j b • v.1.1 g
  rw [unit c v g]
  exact h j b _

private theorem extension_at (c : p.Class) (j : (B.packet p.residual).Occ)
    (hj : (B.packet p.residual).toSupport j = c) (b : (B.P p.residual).family.Full) (v) :
    (R.extension p 1 b c).toLinearEquiv v = (B.packet p.residual).pairing j b • v := by
  subst c
  exact h j b v

omit h in
private theorem weyl (ht : p.t = 0) (w : p.Weyl) : w = 1 := by
  have hempty : IsEmpty (Fin p.t) := by rw [ht]; infer_instance
  exact Weyl.ext (funext fun j => isEmptyElim j) (Equiv.ext fun j => isEmptyElim j)

private theorem mul (ht : p.t = 0) (c : p.Class) : R.ExtensionMultiplicative p c := by
  obtain ⟨j,hj⟩ := c.property
  have eq := h.extension_at c j (Subtype.ext hj)
  intro a b w w' v
  rw [weyl ht w,weyl ht w',mul_one,eq,eq,eq,AddChar.map_add_eq_mul,mul_smul]

private theorem translate_eq (ht : p.t = 0) (c : p.Class) (w : p.Weyl) (m) :
    R.translate p w c m = R.linear.inducing p c m := by
  rw [weyl ht w]
  apply LinearMap.ext
  intro v
  have e := LinearMap.congr_fun ((R.extension p 1 0 c).toIntertwiningMap.isIntertwining' m) v
  change (R.extension p 1 0 c).toLinearEquiv (R.translate p 1 c m v) =
    R.linear.inducing p c m ((R.extension p 1 0 c).toLinearEquiv v) at e
  rwa [extension_one (h.mul ht c),extension_one (h.mul ht c)] at e

private theorem translates (ht : p.t = 0) (c : p.Class) (unit : R.NormalizedUnit p c) :
    ∃ T : R.Translates p c, T.Natural ∧ T.Composes := by
  let I (w w' : p.Weyl) : Representation.IntertwiningMap (R.translate p w' c)
      ((R.translate p w' c).comp (R.lift p w).act.symm.toMonoidHom) :=
    { toLinearMap := LinearMap.id
      isIntertwining' := by
        intro m
        change R.translate p w' c m = R.translate p w' c ((R.lift p w).act.symm m)
        rw [h.translate_eq ht c w' m,h.translate_eq ht c w']
        exact (h.translate_eq ht c w m).symm }
  let T : R.Translates p c := ⟨fun w w' => ParabolicModel.inflate (I w w')⟩
  refine ⟨T,?_,?_⟩
  · intro w w' e f g
    rw [weyl ht w]
    exact unit (ParabolicModel.inflate e.toIntertwiningMap f) g
  intro w w' f g
  rw [weyl ht w,one_mul]
  rfl

/-- Even on a reindexed empty presentation the translates are obtained by
inflating identity maps. No endoscopic comparison at the target is used. -/
theorem empty (ht : p.t = 0) (unit : ∀ c, R.NormalizedUnit p c) : R.ActionLaws p :=
  h.laws unit (fun c => h.translates ht c (unit c)) (h.mul ht)

end ResidualExtension

/-- Data for recovering the extensions by a trace calculation on the Levi. -/
structure ProductTests (R : D.Operators) (p : B.Presentation x) : Prop where
  product : ∃ (U : R.linear.Twists p) (F : R.LeviFactors p),
    R.SignedLifts p U ∧ (∀ j, Function.Involutive (U.θ (p.gl j))) ∧
    ∀ w s, F.ProductIdentity U w s
  translates : ∀ c, ∃ T : R.Translates p c, T.Natural ∧ T.Composes

theorem ProductTests.laws (T : R.ProductTests p) (unit : ∀ c, R.NormalizedUnit p c)
    (he : D.ECR2 p.residual) (hf : (B.packet p.residual).ConstantOnFibers) : R.ActionLaws p := by
  obtain ⟨U,F,hl,hs,hp⟩ := T.product
  have hh (c : p.Class) k (hk : (B.packet p.residual).toSupport k = c) :=
    leviSignedTrace R p U F hl hs he hp c k hk
      (fun j hj => hf j k (congrArg Subtype.val (hj.trans hk.symm)))
  have h : R.ResidualExtension p := fun j b v => ((hh _ j rfl).1 1 b).one_apply v
  refine h.laws unit T.translates fun c => ?_
  obtain ⟨k,hk⟩ := c.property
  exact (hh c k (Subtype.ext hk)).2.2.2

end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
