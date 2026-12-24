import Langlands.Endoscopy.Classification.ResidualTwists
import Langlands.Endoscopy.Classification.PacketDetermination
import Langlands.Endoscopy.Classification.LocalArthurPlaneProof
import Langlands.Endoscopy.CoTempered.GoodPartKeysProof
import Langlands.Endoscopy.Tempered.ResidualSpectrumProof
import Langlands.Representation.Twist.AlgebraProof

/-! # Opposite-component vanishing and the occurrence action -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet
open scoped Classical

universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- The opposite-component part of the full character table vanishes. -/
def DetSupport (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) : Prop :=
  B.C.kind (B.P x).group = .evenO →
    ∀ s f, B.S.OnComponent ((B.P x).family.det s + 1) f →
      B.S.distribution (B.P x) (B.packet x) s f = 0

theorem HasDetAction.support (h : B.HasDetAction x) : B.DetSupport x := by
  intro he s f hf
  obtain ⟨t,⟨a⟩⟩ := h he
  have hf' : B.S.OnComponent ((B.P x).family.det (s + (B.P x).sArthur) + 1) f := by
    rwa [map_add, ECR.Parameter.det_sArthur, add_zero]
  have hw := a.vanish t.commutes_single (s + (B.P x).sArthur) hf'
  rw [ECR.Spectrum.distribution]
  refine mul_eq_zero.mpr (.inr (Eq.trans ?_ hw))
  unfold ECR.Spectrum.weightedValue
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact ((B.S.realize_single _ 1 f).trans (one_mul _)).symm

/-- No regularity or positive-degree index formula is needed at the endpoint. -/
theorem evenAction_of_degree_zero (ht : B.TrivialEndpoint) (h0 : x.G.degree = 0) :
    B.EvenAction x := by
  intro _
  have hi := B.pointIndex_of_degree_zero ht (B.P x).group (by rw [B.group_eq, h0])
  rw [pointIndex, Subgroup.index_eq_one, Subgroup.eq_top_iff'] at hi
  have hall : ∀ y, y ∈ (B.group x).identity := hi
  have hb := CoTempered.blocks_eq_zero_of_dimension_eq_zero (B := B) (B.P x).blocks
    ((B.degree x).trans h0)
  have : IsEmpty (B.P x).I := Fintype.card_eq_zero_iff.mp (B.no_block hb).2
  let t : B.S.DetTwist (B.P x).group :=
    { twist := Equiv.refl _
      involutive := fun _ => rfl
      trace := by
        intro π d f hf
        by_cases hd : d = 0
        · rw [hd, AddChar.map_zero_eq_one, one_mul]; rfl
        have hz (y : (B.group x).X) : f.val y = 0 := by
          apply hf
          change (if y ∈ (B.group x).identity then (0 : ZMod 2) else 1) ≠ d
          rw [ite_eq_left (hall y)]
          exact Ne.symm hd
        have hadd := (B.splitComponentTests x).add f f f (fun y => by rw [hz, zero_add]) π
        have hθ : B.S.theta _ π f = 0 := by
          exact add_left_cancel (hadd.symm.trans (add_zero _).symm)
        change B.S.theta _ π f = _
        rw [hθ, mul_zero] }
  refine ⟨1,t,fun y => ?_,fun c => ?_,⟨⟨Equiv.refl _, fun _ => rfl, fun j s => ?_⟩⟩⟩
  · rw [ite_eq_left (hall y)]; rfl
  · rw [Langlands.twist_one]
    exact ⟨Representation.Equiv.refl _⟩
  · have hs : s = 0 := funext fun j => isEmptyElim j
    have hz : (B.P x).family.det s = 0 := by rw [hs, map_zero]
    rw [hz, AddChar.map_zero_eq_one, one_mul]; rfl

namespace DetSupport

private theorem split_value (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x))
    (s : A (B.P x).I) (f f₁ f₂ : B.S.Test (B.P x).group)
    (h : ∀ c, B.S.theta (B.P x).group c f =
      B.S.theta (B.P x).group c f₁ + B.S.theta (B.P x).group c f₂) :
    B.S.distribution (B.P x) Q s f =
      B.S.distribution (B.P x) Q s f₁ + B.S.distribution (B.P x) Q s f₂ := by
  unfold ECR.Spectrum.distribution
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl ?_)
  intro j _
  rw [h (Q.label j), mul_add]

private theorem component_character (hi : (B.group x).identity.toSubgroup.index = 2) :
    ∃ χ : (B.group x).X →* ℂˣ,
      ∀ y, (χ y : ℂ) = if y ∈ (B.group x).identity then 1 else -1 := by
  let H := (B.group x).identity.toSubgroup
  let χ : (B.group x).X →* ℂˣ :=
    { toFun := fun y => if y ∈ H then 1 else -1
      map_one' := by simp
      map_mul' := by
        intro y z
        have he : y * z ∈ H ↔ (y ∈ H ↔ z ∈ H) := Subgroup.mul_mem_iff_of_index_two hi
        by_cases hy : y ∈ H <;> by_cases hz : z ∈ H <;> simp [he, hy, hz] }
  refine ⟨χ, fun y => ?_⟩
  change ((if y ∈ H then 1 else -1 : ℂˣ) : ℂ) = if y ∈ H then 1 else -1
  split <;> simp

private abbrev detPacket (t : B.S.DetTwist (B.P x).group)
    (hz : (B.P x).family.det (z (B.P x).I) = 0) :
    ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x) where
  Occ := (B.packet x).Occ
  label j := t.twist ((B.packet x).label j)
  pairing j := parityCharacter.compAddMonoidHom ((B.P x).family.evenDet hz).toAddMonoidHom *
    (B.packet x).pairing j

private theorem det_value (t : B.S.DetTwist (B.P x).group)
    (hz : (B.P x).family.det (z (B.P x).I) = 0) (s : A (B.P x).I)
    {f : B.S.Test (B.P x).group} {d : ZMod 2} (hf : B.S.OnComponent d f) :
    B.S.distribution (B.P x) (detPacket t hz) s f =
      parityCharacter ((B.P x).family.det s + d) * B.S.distribution (B.P x) (B.packet x) s f := by
  have hweight (j : (B.packet x).Occ) :
      (detPacket t hz).pairing j ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)) =
        parityCharacter ((B.P x).family.det s) * B.sign x j (s + (B.P x).sArthur) := by
    change parityCharacter ((B.P x).family.det (s + (B.P x).sArthur)) * _ = _
    rw [map_add, ECR.Parameter.det_sArthur, add_zero]
    rfl
  rw [ECR.Spectrum.distribution, ECR.Spectrum.distribution, mul_left_comm (parityCharacter _),
    Finset.mul_sum (a := parityCharacter _)]
  refine congrArg (_ * ·) (Finset.sum_congr rfl ?_)
  intro j _
  rw [hweight j, AddChar.map_add_eq_mul]
  change _ * B.S.theta _ (t.twist ((B.packet x).label j)) f = _
  rw [t.trace _ _ f hf]
  unfold sign
  ring

/-- Reconstruct a model twist and a simultaneous permutation of the occurrences
from the support of the normalized distributions in positive degree. -/
theorem positive (h : B.DetSupport x) (det : PacketDeterminationStatement.{u,v,w,i,g,r,o})
    (hp : 0 < x.G.degree) (hreg : (B.group x).haar.Regular)
    (hz : (B.P x).family.det (z (B.P x).I) = 0) : B.EvenAction x := by
  intro he
  have hzero := h he
  have hi : (B.group x).identity.toSubgroup.index = 2 := by
    rw [← B.group_eq x] at hp
    exact (B.components _ hp).trans (congrArg ECR.Kind.index he)
  obtain ⟨χ,hχ⟩ := component_character hi
  obtain ⟨_,ht,hd⟩ := Tempered.residualSpectrum B x hreg
  obtain ⟨d,hm⟩ := hd χ hχ
  refine ⟨χ,d,hχ,hm,?_⟩
  have hagree : ∀ s f, B.S.distribution (B.P x) (detPacket d hz) s f =
      B.S.distribution (B.P x) (B.packet x) s f := by
    intro s f
    obtain ⟨f₁,f₂,h₁,h₂,h⟩ := ht.split ((B.P x).family.det s) f
    rw [split_value _ s f f₁ f₂ h, split_value (B.packet x) s f f₁ f₂ h,
      det_value d hz s h₁, det_value d hz s h₂, CharTwo.add_self_eq_zero,
      AddChar.map_zero_eq_one, one_mul, hzero s f₂ h₂, mul_zero]
  obtain ⟨e,hl,hc⟩ := (det B x (detPacket d hz) (B.packet x)).1.mp hagree
  exact ⟨⟨e,hl,fun j s => hc j ((B.P x).family.centralRelations.mkQ s)⟩⟩

/-- Regularity is used only on positive-dimensional even orthogonal rows.
The action on the occurrences is a conclusion, even for repeated labels. -/
theorem action (h : B.DetSupport x) (det : PacketDeterminationStatement.{u,v,w,i,g,r,o})
    (ht : B.TrivialEndpoint)
    (hr : B.C.kind (B.P x).group = .evenO → 0 < x.G.degree →
      (B.group x).haar.Regular ∧ (B.P x).family.det (z (B.P x).I) = 0) :
    B.EvenAction x := by
  intro he
  rcases Nat.eq_zero_or_pos x.G.degree with h0 | hp
  · exact evenAction_of_degree_zero ht h0 he
  · obtain ⟨hreg,hz⟩ := hr he hp
    exact h.positive det hp hreg hz he

end DetSupport

/-- The determinant on the central representative reads off the parity of the
whole standard degree. The two blocks in each dual pair cancel modulo two. -/
theorem central_det_degree (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b) :
    (B.P x).family.det (z (B.P x).I) = (x.G.degree : ZMod 2) := by
  have dual : B.C.dim ∘ B.C.dualConj = B.C.dim := funext hd
  rw [← B.degree, ECR.Catalog.dimension, ECR.Parameter.blocks, ECR.Catalog.expand,
    Multiset.map_add, Multiset.map_add, Multiset.map_map, Multiset.map_map, dual,
    Multiset.sum_add, Multiset.sum_add, Nat.cast_add, Nat.cast_add, add_right_comm,
    CharTwo.add_self_eq_zero, zero_add]
  change _ = ((∑ j, B.C.dim ((B.P x).block j) : ℕ) : ZMod 2)
  simp [GoodFamily.det, dimParity, ECR.Parameter.family, z]

theorem evenAction_iff_detSupport (det : PacketDeterminationStatement.{u,v,w,i,g,r,o})
    (ht : B.TrivialEndpoint) (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (hr : B.C.kind (B.P x).group = .evenO → 0 < x.G.degree → (B.group x).haar.Regular) :
    B.EvenAction x ↔ B.DetSupport x := by
  refine ⟨fun h => h.hasDetAction.support, fun h => h.action det ht ?_⟩
  intro he hp
  refine ⟨hr he hp, ?_⟩
  rw [B.central_det_degree x hd]
  rw [B.kind, B.group_eq] at he
  generalize x.G = G at he ⊢
  cases G <;> simp_all only [Index.kind, Index.degree, Nat.cast_mul, Nat.cast_ofNat,
    CharTwo.two_eq_zero, zero_mul, reduceCtorEq]

end Langlands.Endoscopy.Classification.PacketTable
