import Langlands.Endoscopy.Classification.ProperComparison
import Langlands.Endoscopy.Classification.InductionLevel
import Langlands.Endoscopy.Classification.LeviSignedTraceProof
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.Twist.SubquotientProof
import Langlands.Representation.Twist.SmoothProof
import Langlands.Representation.Jacquet.IwahoriStablePairingData

/-! # Parabolic contraction and generation for the packet table -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u v w i g r o a

namespace ParabolicModel
variable {G M : Type g} [Group G] [TopologicalSpace G] [Group M] [TopologicalSpace M]
    {A : ParabolicModel G M} {N L X : Subgroup G}

/-- Cofinal compact open subgroups with one-sided contraction relative to
upper, Levi and opposite groups. Projection must kill the upper subgroup. -/
structure Contracting (A : ParabolicModel G M) (N L X : Subgroup G) : Prop where
  upper : N ≤ A.P
  levi : L ≤ A.P
  normalizes : L ≤ Subgroup.normalizer N
  radical : ∀ p : A.P, p.val ∈ N → A.project p = 1
  cofinal : ∀ O : Set G, IsOpen O → (1 : G) ∈ O →
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ O ∧
      ∃ g, Jacquet.IsIwahoriContraction K N L X g

namespace Contracting

theorem of_opposite (hN : N ≤ A.P) (hL : L ≤ A.P) (hn : L ≤ Subgroup.normalizer N)
    (hπ : ∀ p : A.P, p.val ∈ N → A.project p = 1) {g : G}
    (hc : Jacquet.HasOppositeIwahoriContractionBasis N L X g) : A.Contracting N L X := by
  refine ⟨hN,hL,hn,hπ,?_⟩
  intro O ho h1
  obtain ⟨K,hK,hle,hg,_⟩ := hc O ho h1
  exact ⟨K,hK,hle,g,hg⟩

variable (C : A.Contracting N L X)
include C

private theorem small (H : Subgroup G) (U : OpenSubgroup H) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K.toSubgroup.comap H.subtype ≤ U.toSubgroup ∧
      ∃ g, Jacquet.IsIwahoriContraction K N L X g := by
  obtain ⟨O,ho,hU⟩ := isOpen_induced_iff.mp U.isOpen
  have h1 : (1 : G) ∈ O := by
    change (1 : H) ∈ (Subtype.val : H → G) ⁻¹' O
    rw [hU]
    exact U.one_mem
  obtain ⟨K,hK,hle,hg⟩ := C.cofinal O ho h1
  refine ⟨K,hK,?_,hg⟩
  intro x hx
  change x ∈ (U : Set H)
  rw [← hU]
  exact hle hx

theorem basis : InductionBasis A.P N L X :=
  ⟨C.upper,C.levi,C.normalizes,C.small L⟩

/-- Every smooth character of the inducing subgroup kills the upper group. -/
theorem trivial (χ : Induction.SmoothCharacter ℂ A.P) (p : A.P) (hp : p.val ∈ N) :
    χ.toMonoidHom p = 1 := by
  obtain ⟨K,_,hle,g,hg⟩ := C.small A.P ⟨χ.toMonoidHom.ker,χ.isOpen_ker⟩
  obtain ⟨s,hs⟩ := hg.exhaust _ hp
  let a : A.P := ⟨g ^ s,pow_mem (C.levi hg.mem_levi) s⟩
  have h : χ.toMonoidHom (a * p * a⁻¹) = 1 :=
    hle (show a * p * a⁻¹ ∈ K.toSubgroup.comap A.P.subtype from hs)
  rw [map_mul,map_mul,map_inv,mul_comm (χ.toMonoidHom a),mul_assoc,
    mul_inv_cancel,mul_one] at h
  exact h

variable [IsTopologicalGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]

theorem finite {π : Representation ℂ M V} (hi : π.IsIrreducible) (hs : IsSmooth π)
    (ha : IsAdmissible (A.ind π)) (hss : (A.ind π).IsSemisimpleRepresentation) :
    Module.Finite (MonoidAlgebra ℂ G) (A.ind π).asModule := by
  apply C.basis.finite _ _ _ ha hss
  · exact (isIrreducible_twist_iff _ _).mpr ((CuspidalSupport.isIrreducible_comp_iff π
      A.project (fun m => ⟨A.lift m,A.section_eq m⟩)).mpr hi)
  · exact (isSmooth_twist_iff _ _ A.half.isOpen_ker).mpr (isSmooth_comp _ A.contProject hs)
  · intro p hp v
    change (A.half.toMonoidHom p : ℂ) • π (A.project p) v = v
    rw [C.trivial A.half p hp,C.radical p hp]
    simp

end Contracting
end ParabolicModel

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}
    {H : (B.P x).family.Full → B.S.Test (B.P x).group → ℂ}
    {N L X : Subgroup (B.group x).X}

theorem finite_of_contraction (C : (R.model p).Contracting N L X) (c : p.Class)
    (hu : IsUnitarizable (R.ind p c)) :
    Module.Finite (MonoidAlgebra ℂ (B.group x).X) (R.ind p c).asModule :=
  C.finite (R.inducing_simple p c) (R.inducing_admissible p c).1 (R.adm p c)
    (admissibleUnitarySemisimplicity (B.group x).X
      (Renard.CompactRepresentation.HermitianProof.compactOpenCofinal (B.group x).X)
      _ _ (R.adm p c) hu)

/-- Only one positive presentation needs a contraction basis. -/
theorem ProperComparison.of_contraction (C : R.ProperComparison.{u,v,w,i,g,r,o,a} x H)
    (laws : ∀ q : B.Presentation x, 0 < q.t → R.ActionLaws q)
    (pairs : B.C.kind (B.P x).group = .evenO → ∀ q : B.Presentation x, 0 < q.t → R.SignedPairs q)
    (unit : ∀ q : B.Presentation x, 0 < q.t → ∀ c : q.Class, IsUnitarizable (R.ind q c))
    (hp : 0 < p.t) (geom : (R.model p).Contracting N L X) :
    ∃ Q, R.ProperPacket.{u,v,w,i,g,r,o,a} x H Q :=
  ProperComparison.exists_packet.{u,v,w,i,g,r,o,a} C laws pairs unit p hp
    (fun c => finite_of_contraction.{u,v,w,i,g,r,o,a} geom c (unit p hp c))

end PacketTable.Transfers.Operators
end Langlands.Endoscopy.Classification
