import Langlands.Endoscopy.ECR.DerivativeProjection

/-! # Identifying an individual derivative by its packet character -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SignOccurrence
open Langlands.Endoscopy.Parameter Packet Packet.BlockProjection Packet.JordanOrder
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u v w i l g r o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {S : Spectrum.{u,v,w,g,r} C}
    {X : SignOccurrence.{u,v,w,i,l,g,r,o} R S}

/-- Packet data and an identity of weighted formal characters on the full
component quotient. The derivative is recorded on irreducible classes. -/
structure PacketDerivative (X : SignOccurrence.{u,v,w,i,l,g,r,o} R S)
    (keep : Finset X.param.I) (a : X.param.I → ℕ) where
  discrete : X.Discrete
  change : X.BlockChange keep a
  packet : Spectrum.PacketAt.{u,v,w,i,g,r,o} S change.param
  sign : S.Irr change.param.group → ℂ
  D : S.Irr X.param.group → (S.Irr change.param.group →₀ ℂ)
  source : Function.Injective X.old.pairing
  target : Function.Bijective packet.pairing
  identity : X.old.WeightedIdentity packet (change.respects discrete).quotient.toAddMonoidHom
    (fun z => D (X.old.label z)) (fun z => Finsupp.single (packet.label z) 1)

namespace PacketDerivative
variable {keep : Finset X.param.I} {a : X.param.I → ℕ} (A : X.PacketDerivative keep a)

/-- The target occurrence at a specified packet index. -/
def member (z : A.packet.Occ) : SignOccurrence R S :=
  ⟨A.change.param, A.change.blocks, A.packet, z, A.sign⟩

/-- The target character pulls back to the chosen source character. -/
def Matches (z : A.packet.Occ) : Prop := ∀ b, X.old.pairing X.index b =
  A.packet.pairing z ((A.change.respects A.discrete).quotient b)

theorem retains {z : A.packet.Occ} (h : A.Matches z) : X.Retains (A.member z) keep a := by
  refine ⟨A.change.good,A.change.f,A.change.covers,fun j =>
    ⟨A.change.base j,A.change.length j,?_⟩⟩
  have he := h (X.param.family.gen (A.change.f j))
  exact (he.trans (congrArg (A.packet.pairing z)
    ((A.change.respects A.discrete).quotient_gen j))).symm

theorem eq_single {z : A.packet.Occ} (h : A.Matches z) :
    A.D (X.old.label X.index) = Finsupp.single (A.packet.label z) 1 :=
  A.identity.matching A.source A.target.1 (A.change.respects A.discrete).surjective
    (i := X.index) (j := z) h

theorem nonzero_iff : A.D (X.old.label X.index) ≠ 0 ↔
    Descendable (X.old.pairing X.index) A.change.f A.change.param.family := by
  rw [← A.change.descends_iff A.discrete]
  exact A.identity.nonzero_iff A.source A.target (A.change.respects A.discrete).surjective
    (fun _ => Finsupp.single_ne_zero.mpr one_ne_zero) X.index

theorem existsUnique_match (hn : A.D (X.old.label X.index) ≠ 0) : ∃! z, A.Matches z := by
  obtain ⟨χ,hχ⟩ := (A.change.descends_iff A.discrete).mpr (A.nonzero_iff.mp hn)
  obtain ⟨z,rfl⟩ := A.target.2 χ
  refine ⟨z,hχ,fun y hy => A.target.1 ?_⟩
  ext b
  obtain ⟨x,rfl⟩ := (A.change.respects A.discrete).surjective b
  exact (hy x).symm.trans (hχ x)

theorem eq_single_iff (hl : Function.Injective A.packet.label) (z : A.packet.Occ) :
    A.D (X.old.label X.index) = Finsupp.single (A.packet.label z) 1 ↔ A.Matches z := by
  refine ⟨fun he => ?_, A.eq_single⟩
  obtain ⟨y,hy,_⟩ := A.existsUnique_match (by rw [he]; exact Finsupp.single_ne_zero.mpr one_ne_zero)
  have e : y = z := hl (Finsupp.single_left_injective (one_ne_zero : (1 : ℂ) ≠ 0)
    ((A.eq_single hy).symm.trans he))
  exact e ▸ hy

theorem lower_nonzero_iff {j : X.param.I} (B : X.PacketDerivative Finset.univ (X.lower j))
    (hj : 2 < X.length j) : B.D (X.old.label X.index) ≠ 0 ↔ CanLower X.length X.base X.value j :=
  B.nonzero_iff.trans (B.change.lower_iff B.discrete hj)

theorem remove_nonzero_iff {j : X.param.I}
    (B : X.PacketDerivative (Finset.univ.erase j) X.length) :
    B.D (X.old.label X.index) ≠ 0 ↔ X.value j = 1 :=
  B.nonzero_iff.trans (B.change.remove_iff B.discrete)

end PacketDerivative
end Langlands.Endoscopy.ECR.SignOccurrence
