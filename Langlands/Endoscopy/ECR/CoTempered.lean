import Langlands.Endoscopy.ECR.Relations
import Langlands.Endoscopy.Packet.GeneratorSign

/-! # Co-tempered packet sums and the transfer of Aubert involutions -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet
open scoped Classical

universe u v w i g r o l
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : Parameter.{u,v,w,i} C}

theorem Parameter.sArthur_eq (P : Parameter C) :
    P.sArthur = arthurElement (fun i => C.arthurDim (P.block i)) := by
  funext j
  simp [sArthur, arthurElement, Finset.sum_apply, e]

/-- Data on the component presentation of the target parameter. The old packet is
transported from the tempered side. The two sign identities concern the old pairing
and the virtual character of the Aubert involution, respectively. -/
structure AubertData (S : Spectrum.{u,v,w,g,r} C) (P : Parameter.{u,v,w,i} C) where
  Class : Type l
  D : Class → Class
  invol : Function.Involutive D
  weights : ∀ i, WeightString D (C.arthurDim (P.block i))
  iso : ∀ i j, P.family.iso.r i j → (weights i).classes = (weights j).classes
  old : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P
  dual : S.Irr P.group → S.Irr P.group
  beta : ℂ
  sign : S.Irr P.group → ℂ
  pairing : ∀ j, old.pairing j (P.family.centralRelations.mkQ P.sArthur) = beta * sign (old.label j)
  virtual : A P.I → S.Irr P.group → S.Test P.group → ℂ
  character : ∀ x j f, S.Support P x f →
    virtual x (old.label j) f = sign (old.label j) * S.theta P.group (dual (old.label j)) f

namespace AubertData
variable (B : AubertData S P)

/-- The co-tempered packet on the same quotient. -/
def packet : S.PacketAt P :=
  P.family.coTemperedPacket B.D (fun i => (B.weights i).classes) B.iso B.old B.dual

/-- The correction character pulled back to the occurrence module. -/
def correction (x : A P.I) : ℂ :=
  P.family.overlapCharacter B.D (fun i => (B.weights i).classes) B.iso
    (P.family.centralRelations.mkQ x)

/-- Normalized sum with the old pairing at `x` and virtual Aubert characters. -/
def aubertSum (x : A P.I) (f : S.Test P.group) : ℂ :=
  (↑(C.kind P.group).index : ℂ)⁻¹ *
    ∑ j : B.old.Occ, B.old.pairing j (P.family.centralRelations.mkQ x) * B.virtual x (B.old.label j) f

theorem pairing_shift (j : B.old.Occ) (x : A P.I) :
    B.packet.pairing j (P.family.centralRelations.mkQ (x + P.sArthur)) =
      B.correction x * B.old.pairing j (P.family.centralRelations.mkQ x) *
        (B.beta * B.sign (B.old.label j)) := by
  rw [map_add, AddChar.map_add_eq_mul, ← B.pairing j, P.sArthur_eq]
  congr 1
  exact P.family.coTemperedPacket_arthurElement B.weights B.iso B.invol B.old B.dual j

theorem distribution (x : A P.I) (f : S.Test P.group) (hs : S.Support P x f) :
    S.distribution P B.packet x f = B.correction x * B.beta * B.aubertSum x f := by
  unfold Spectrum.distribution aubertSum
  rw [mul_left_comm (B.correction x * B.beta)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [B.pairing_shift j x, B.character x j f hs]
  change _ * S.theta P.group (B.dual (B.old.label j)) f = _
  ring

theorem connectedValue (h : S.ConnectedTest P.group) :
    S.connectedValue P B.packet h = B.beta * B.aubertSum 0 h.val := by
  have hs : S.Support P 0 h.val :=
    fun _ => ⟨fun _ => h.property, fun hn => (hn P.family.plus.zero_mem).elim⟩
  rw [Spectrum.connectedValue, B.distribution 0 h.val hs]
  simp [correction]

/-- Transfer to the virtual twisted GL character and the GL normalization imply ECR1. -/
theorem ecr1 (L : Principal S P) (twisted : {f : L.Coset → ℂ // L.test f} → ℂ)
    (transfer : ∀ f h, L.matching L.principal f h → twisted f = B.aubertSum 0 h.val)
    (normalization : ∀ f, L.extendedTheta f = B.beta * twisted f) :
    ECR1Statement B.packet L := by
  intro f h hm
  rw [B.connectedValue, normalization f, transfer f h hm]

/-- Transfer to both connected factors, together with the sign comparison, implies ECR2. -/
theorem ecr2 {x : A P.I} (H : Endoscopic S P x)
    (U : AubertData S H.split.pos.param) (V : AubertData S H.split.neg.param)
    (hpos : H.posPacket = U.packet) (hneg : H.negPacket = V.packet)
    (hsign : B.correction x * B.beta = U.beta * V.beta)
    (transfer : ∀ f, S.Support P x f → ∀ h, H.Matches f h →
      B.aubertSum x f = U.aubertSum 0 h.1.val * V.aubertSum 0 h.2.val) :
    ECR2Statement B.packet H := by
  intro f hs h hm
  rw [Endoscopic.value, hpos, hneg, U.connectedValue, V.connectedValue,
    B.distribution x f hs, hsign, transfer f hs h hm]
  ring

end AubertData
end Langlands.Endoscopy.ECR
