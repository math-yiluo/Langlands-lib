import Langlands.Endoscopy.Classification.SignedActionApplication
import Langlands.Endoscopy.Classification.LeviSignedTraceProof
import Langlands.Endoscopy.Classification.MultiplicativeActionProof
import Langlands.Endoscopy.Classification.ActsOfALIRProof
import Langlands.Endoscopy.TwistedGL.StandardDescentProof

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Whittaker
open scoped Classical
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- Choose one normalized descent per occurring label, including across repeated blocks. -/
theorem GeneralLinear.exists_twists (L : B.GeneralLinear) (p : B.Presentation x)
    (θ : ∀ b, MulAut (L.points b)) (S : L.Sources p θ) :
    ∃ U : L.Twists p, L.Descends p θ S U := by
  have hs (b) (hb : ∃ j, p.gl j = b) :=
    (TwistedGL.standardDescent (S b hb).twist (S b hb).square (S b hb).q (S b hb).projection).1
  let T (b) : L.factor b ≃ₗ[ℂ] L.factor b :=
    if hb : ∃ j, p.gl j = b then (hs b hb).exists.choose else LinearEquiv.refl ℂ _
  have ht (b) (hb : ∃ j, p.gl j = b) :
      TwistedGL.IsArthurDescent (L.factor b).representation (S b hb).twist (T b) := by
    rw [show T b = (hs b hb).exists.choose from dite_eq_left hb]
    exact (hs b hb).exists.choose_spec
  exact ⟨⟨θ, T, fun j => (ht _ ⟨j, rfl⟩).1, fun j => (ht _ ⟨j, rfl⟩).2.1⟩, rfl, ht⟩

namespace Transfers.Operators
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} {R : D.Operators} {p : B.Presentation x}
    {U : R.linear.Twists p} {c : p.Class}

set_option maxHeartbeats 1000000 in
private theorem residual_values (hl : R.SignedLifts p U) (hunit : R.NormalizedUnit p c)
    {T : R.Translates p c} (hn : T.Natural) (hcomp : T.Composes)
    (he : R.ExtensionMultiplicative p c)
    (hs : ∀ k, (B.packet p.residual).toSupport k = c →
      ∀ b, R.ScalarAt p U 1 b c ((B.packet p.residual).pairing k b)) :
    R.ResidualValues p c (action hunit hn hcomp he) := by
  intro k hk b ε
  have hid (m) : (R.lift p 1).act.symm m = m := by
    apply (R.lift p 1).act.injective
    rw [(R.lift p 1).act.apply_symm_apply, hl]
    rfl
  have eq (v) : R.extension p 1 b c v = (B.packet p.residual).pairing k b • v :=
    (hs k hk b).one_apply v
  refine ⟨?_, ?_, ?_⟩
  · intro f g
    change R.linear.inducing p c ((R.lift p 1).act.symm ((1, ε)⁻¹))
      ((R.normalized p 1 c f).1.1 g) = _
    rw [hid, hunit]
  · intro v
    rw [eq, map_smul]
  · intro f
    apply space_ext
    intro g
    change R.extension p 1 b c ((R.normalized p 1 c f).1.1 g) =
      (B.packet p.residual).pairing k b • f.1.1 g
    rw [eq, hunit]

set_option maxHeartbeats 800000 in
private theorem action_on_class (hl : R.SignedLifts p U)
    (F : R.LeviFactors p) (hs : ∀ j, Function.Involutive (U.θ (p.gl j)))
    (he : D.ECR2 p.residual) (hp : ∀ w s, F.ProductIdentity U w s)
    (hf : (B.packet p.residual).ConstantOnFibers)
    (hunit : R.NormalizedUnit p c) (ht : ∃ T : R.Translates p c, T.Natural ∧ T.Composes) :
    ∃ A : p.Normalizer →* Module.End ℂ (R.Space p c),
      (∀ z, (R.selfMap p z c).toLinearMap = A (p.word z)) ∧
      R.RebasedValues p c A ∧ R.ResidualValues p c A ∧
      (∀ w, Function.Bijective (R.normalized p w c)) ∧
      ∀ z, Function.Bijective (R.selfMap p z c) := by
  have hh (c : p.Class) k (hk : (B.packet p.residual).toSupport k = c) :=
    leviSignedTrace R p U F hl hs he hp c k hk
      (fun j hj => hf j k (congrArg Subtype.val (hj.trans hk.symm)))
  let k := c.property.choose
  have hk : (B.packet p.residual).toSupport k = c := Subtype.ext c.property.choose_spec
  have hn := ht.choose_spec.1
  have hcomp := ht.choose_spec.2
  have hc := (hh c k hk).2.1
  have hmul := (hh c k hk).2.2.2
  refine ⟨action hunit hn hcomp hmul, R.selfMap_eq_pairedOp p c, ?_,
    residual_values hl hunit hn hcomp hmul (fun j hj => (hh c j hj).1 1),
    normalized_bijective hunit hn hcomp hmul,
    selfMap_bijective hunit hn hcomp hmul⟩
  intro n l f g
  exact (hc n.2 (Multiplicative.toAdd n.1) l ((R.normalized p n.2 c f).1.1 g)).symm

set_option maxHeartbeats 1000000 in
/-- Assemble the normalized descents, the product trace calculation and the unpaired laws. -/
theorem signedActionApplication : SignedActionApplicationStatement := by
  intro W _ _ K B D R x p θ S
  let U := (R.linear.exists_twists p θ S).choose
  have hu := (R.linear.exists_twists p θ S).choose_spec
  refine ⟨U, hu, ?_⟩
  intro F hl hθ he hp hf hunit ht
  have hs : ∀ j, Function.Involutive (U.θ (p.gl j)) := by rw [hu.1]; exact hθ
  have h := fun c => action_on_class hl F hs he hp hf (hunit c) (ht c)
  exact ⟨h, finiteActionOrder R p p.word (fun c => ⟨(h c).choose, (h c).choose_spec.1⟩)⟩

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
