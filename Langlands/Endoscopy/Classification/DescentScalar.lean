import Langlands.Endoscopy.Classification.IdentityParabolic
import Langlands.Endoscopy.Classification.ActsOfALIRProof

/-! # Scalar action on a packet with repeated labels -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a

namespace Summands
open private zero_of_ne from Langlands.Endoscopy.Classification.ActsOfALIRProof

/-- When the eigenvalue depends only on the label, it applies to every copy. -/
theorem scalar_on_copies {L : LocalGroup.{g}} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ L.X V} {J : Type*} [Fintype J] {q : J → LocalGroup.Irr.{g,r} L}
    (S : Summands ρ (fun j => (L.model (q j)).representation))
    (T : ρ.IntertwiningMap ρ) (z : J → ℂ)
    (eigen : ∀ k y, T (S.inc k y) = z k • S.inc k y)
    (same : ∀ j k, q j = q k → z j = z k) (j : J)
    (ι : (L.model (q j)).representation.IntertwiningMap ρ) (y : L.model (q j)) :
    T (ι y) = z j • ι y := by
  rw [← S.total (ι y), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : q j = q k
  · rw [same j k h, eigen]
  have he := zero_of_ne h ((S.proj k).comp ι)
  have hz : S.proj k (ι y) = 0 := congrArg (fun f : (L.model (q j)).representation.IntertwiningMap
    (L.model (q k)).representation => f y) he
  rw [hz, map_zero, map_zero, smul_zero]

end Summands

namespace PacketTable.Transfers.Operators
open Presentation
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}

/-- A simultaneous marking can be used separately at each residual occurrence. -/
theorem Models.acts {M : R.ActionAt p} (h : R.Models p M)
    (ht : ∀ (z : p.Word) f, B.S.distribution (B.P x) (B.packet x)
      (p.component z + (B.P x).sArthur) f = R.value p z f)
    (hc : (B.packet x).ConstantOnFibers) : ∃ N, R.Realizes p N ∧ R.Acts p N := by
  obtain ⟨d⟩ := M.marking
  obtain ⟨e,hl,hχ⟩ := ((componentInduction M).2 d).2.2 (B.packet x) |>.mp (h.compare ht)
  let N : p.Counts :=
    { Summand := M.summand
      label := M.label
      matchOcc := e
      preserves := hl }
  refine ⟨N, ⟨⟨M.splitting⟩,fun j s => (hχ j _).trans (d.restricts j s)⟩, ?_⟩
  intro z j c ι y
  let b := (B.P x).family.centralRelations.mkQ (p.component z)
  have same (k l : M.summand c.val) (he : M.label c.val k = M.label c.val l) :
      B.sign x (N.matchOcc ⟨j.1,k⟩) (p.component z) = B.sign x (N.matchOcc ⟨j.1,l⟩) (p.component z) := by
    unfold sign
    rw [hc _ _ ((N.preserves ⟨j.1,k⟩).trans (he.trans (N.preserves ⟨j.1,l⟩).symm))]
  refine (d.split j.1).scalar_on_copies (R.selfMap p z c)
    (fun k => B.sign x (N.matchOcc ⟨j.1,k⟩) (p.component z)) ?_ same j.2 ι y
  intro k v
  have eq : B.sign x (N.matchOcc ⟨j.1,k⟩) (p.component z) = d.character ⟨j.1,k⟩ b :=
    hχ ⟨j.1,k⟩ b
  rw [eq]
  exact (congrArg (fun T : (R.ind p c).IntertwiningMap (R.ind p c) =>
    T ((d.split j.1).inc k v)) (h j.1 z).symm).trans (d.eigen j.1 k b v)

/-- Operator comparison with the geometric identity-parabolic conditions. -/
structure DescentTests (R : D.Operators) (x : Key K) : Prop where
  geometry : (R.model (whole B x)).IsIdentity
  tests : R.OperatorTests x

theorem DescentTests.model (h : R.DescentTests x) : R.WholeModel x :=
  (h.tests.descent (whole B x)).1.wholeModel h.geometry

theorem DescentTests.relations (h : R.DescentTests x) :
    D.ECR1 x ∧ D.ECR2 x ∧ R.ALIR x ∧ B.EvenAction x ∧ (B.packet x).ConstantOnFibers ∧ R.Scalar x := by
  obtain ⟨h₁,h₂,ha,he,hc⟩ := h.tests.relations h.model
  refine ⟨h₁,h₂,ha,he,hc,fun p => ?_⟩
  obtain ⟨hd,⟨l⟩⟩ := h.tests.descent p
  obtain ⟨M,hm⟩ := hd.models l
  exact hm.acts (fun z f => (ha.2 p z f).1) hc

end PacketTable.Transfers.Operators
end Langlands.Endoscopy.Classification
