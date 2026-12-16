import Langlands.Endoscopy.ECR.SmallFactor

/-! # A discrete packet comparison from the two Jacquet diagrams -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet DerivativeRank
open scoped Classical
universe u v w i g r o t z l
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}

namespace Spectrum
variable {P Q : Parameter C} {L : S.PacketAt P} {M : S.PacketAt Q}

/-- Transfer of the source belongs to its rank. In those coordinates
its normalized character is specified on one component and vanishes on
the complementary component in the full even orthogonal case. -/
structure SourceTests (S : Spectrum.{u,v,w,g,r} C) {P : Parameter C} (L : S.PacketAt P)
    (x : A P.I) (v : S.Irr P.group →₀ ℂ) : Prop where
  prescribed : ∀ f, S.Support P (x + P.sArthur) f → S.realize P.group v f =
    (↑(C.kind P.group).index : ℂ) * S.distribution P L (x + P.sArthur) f
  other : C.kind P.group = .evenO → ∀ f, S.OnComponent (P.family.det x + 1) f →
    S.realize P.group v f = 0

theorem SourceTests.eq_packet {x : A P.I} {v : S.Irr P.group →₀ ℂ}
    (h : S.SourceTests L x v) (hi : LinearIndependent ℂ (S.theta P.group))
    (ht : C.kind P.group = .evenO → S.ComponentTests P.group ∧
      ∃ d : S.DetTwist P.group, Nonempty (d.PacketAction L)) :
    v = L.packetVector (P.family.centralRelations.mkQ x) := by
  let b := P.family.centralRelations.mkQ x
  have hp (f : S.Test P.group) (hf : S.Support P x f) :
      S.realize P.group v f = S.weightedValue L (fun π => Finsupp.single π 1) b f := by
    rw [h.prescribed f ((S.support_shift P x f).mpr hf), S.distribution_shift,
      S.weightedValue_single]
  apply S.realize_injective hi
  funext f
  rw [PairedPacket.packetVector, ← S.weightedValue_eq L (fun π => Finsupp.single π 1)]
  by_cases he : C.kind P.group = .evenO
  · obtain ⟨tests,d,⟨act⟩⟩ := ht he
    obtain ⟨f₁,f₂,h₁,h₂,ha⟩ := tests.split (P.family.det x) f
    rw [S.realize_add_test ha, S.weightedValue_add_test _ _ _ ha, h.other he f₂ h₂,
      act.vanish d.commutes_single x h₂, hp f₁ (S.support_of_component h₁)]
  · exact hp f (fun e => (he e).elim)

/-- Ordinary transfer on two stable subspaces. Each twisted calculation
is of order at most one. All formal derivative coordinates come from `F`. -/
structure SmallComparison (S : Spectrum.{u,v,w,g,r} C) {P Q : Parameter C}
    (L : S.PacketAt P) (M : S.PacketAt Q) {U : Type t}
    (F : Module.End ℕ (U →₀ ℕ)) (s : S.Irr P.group ↪ U) (a : S.Irr Q.group ↪ U)
    (copies : Finset P.I) (x : A P.I) (y : A Q.I) where
  left : SmallFactor.{u,v,w,i,g,r,o,t,z} S
  right : SmallFactor.{u,v,w,i,g,r,o,t,z} S
  negative : left.copies.card = (copies.filter fun j => x j ≠ 0).card
  positive : right.copies.card = (copies.filter fun j => x j = 0).card
  transfer : left.A.stable →ₗ[ℂ] right.A.stable →ₗ[ℂ] (U →₀ ℂ)
  compatible : DividedTransfer.Compatible (X := ↥left.A.stable) (Y := ↥right.A.stable)
    ((complexEnd left.F).restrict left.A.invariant)
    ((complexEnd right.F).restrict right.A.invariant) (complexEnd F) transfer
  value : S.Irr P.group →₀ ℂ
  source : transfer ⟨packet left.src left.L, left.start⟩ ⟨packet right.src right.L, right.start⟩ =
    Finsupp.linearCombination ℂ (fun p => Finsupp.single (s p) 1) value
  tests : S.SourceTests L x value
  target : ∀ f, S.Support Q (y + Q.sArthur) f →
    S.realize Q.group (Finsupp.lcomapDomain (R := ℂ) a a.injective
      (transfer ⟨packet left.tgt left.M, left.finish⟩ ⟨packet right.tgt right.M, right.finish⟩)) f =
      (↑(C.kind Q.group).index : ℂ) * S.distribution Q M (y + Q.sArthur) f

namespace SmallComparison
variable {U : Type t} {F : Module.End ℕ (U →₀ ℕ)} {s : S.Irr P.group ↪ U}
    {a : S.Irr Q.group ↪ U} {copies : Finset P.I} {x : A P.I} {y : A Q.I}
    (B : S.SmallComparison L M F s a copies x y)

def diagram (hi : LinearIndependent ℂ (S.theta P.group))
    (ht : C.kind P.group = .evenO → S.ComponentTests P.group ∧
      ∃ d : S.DetTwist P.group, Nonempty (d.PacketAction L)) :
    S.JacquetDiagram L M (coeff F copies.card s a) copies x y B.left.datum B.right.datum where
  negative := B.negative
  positive := B.positive
  first := B.left.side
  second := B.right.side
  W := U →₀ ℂ
  J := complexEnd F
  input := fun p => Finsupp.single (s p) 1
  output := Finsupp.lcomapDomain a a.injective
  derivative := fun _ => project_divided F s a _ _
  transfer := B.transfer
  compatible := B.compatible
  source := by
    have he := B.source
    rw [B.tests.eq_packet hi ht, PairedPacket.packetVector, map_sum] at he
    simpa only [map_smul, Finsupp.linearCombination_single, one_smul] using! he
  target := by
    intro f hf
    rw [B.left.finish_eq, B.right.finish_eq]
    exact B.target f hf

end SmallComparison
end Spectrum

namespace SignOccurrence
open Langlands.Endoscopy.Parameter Packet.BlockProjection
open Langlands.LocalFactor CommonClosure
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {s : QuadraticWeilLift F E} {R : WeilCatalog C s}
    {X : SignOccurrence.{u,v,w,i,l,g,r,o} R S} {keep : Finset X.param.I} {a : X.param.I → ℕ}

/-- A single-copy packet derivative in the coordinates of a natural
Jacquet operator, from stable twisted factors and ordinary transfer. -/
def PacketDerivative.ofSmallComparisons (hd : X.Discrete) (B : X.BlockChange keep a)
    {j : X.param.I} (h : X.SingleChange j keep a)
    (M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S B.param)
    (sign : S.Irr B.param.group → ℂ) {U : Type t} (J : Module.End ℕ (U →₀ ℕ))
    (src : S.Irr X.param.group ↪ U) (tgt : S.Irr B.param.group ↪ U)
    (hs : Function.Injective X.old.pairing) (hm : Function.Bijective M.pairing)
    (hi : LinearIndependent ℂ (S.theta X.param.group))
    (hi' : LinearIndependent ℂ (S.theta B.param.group))
    (ht : C.kind X.param.group = .evenO → S.ComponentTests X.param.group ∧
      ∃ d : S.DetTwist X.param.group, Nonempty (d.PacketAction X.old))
    (ht' : C.kind B.param.group = .evenO →
      S.TwistComparison X.old M (coeff J (X.copies j).card src tgt))
    (hc : ∀ x, Nonempty (Spectrum.SmallComparison.{u,v,w,i,g,r,o,t,z,_,_,_,_}
      S X.old M J src tgt (X.copies j) x (project B.f x))) : X.PacketDerivative keep a := by
  refine ofDiagrams hd B h M sign (coeff J (X.copies j).card src tgt) hs hm hi' ht' ?_
  intro x
  obtain ⟨D⟩ := hc x
  exact ⟨D.left.datum, D.right.datum, ⟨D.diagram hi ht⟩⟩

end SignOccurrence
end Langlands.Endoscopy.ECR
