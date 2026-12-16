import Langlands.Endoscopy.ECR.ScalarRecursion
import Langlands.Endoscopy.ECR.SupportedPackets
import Langlands.Endoscopy.Packet.DividedTransfer

/-! # The highest derivative comparison from the order-one Jacquet diagram -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet
open scoped Classical
universe u v w i g r o l t
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}

namespace Spectrum

/-- The stable packet vector and its successive derivatives in a common
space. `output` represents the specified target combinations in that space. -/
structure StableSide (N : ScalarDatum.{u,v,w,i,g,r,o} S) where
  V : Type t
  [add : AddCommGroup V]
  [scalars : Module ℂ V]
  J : Module.End ℂ V
  start : V
  output : (S.Irr N.Q.group →₀ ℂ) →ₗ[ℂ] V
  top : divided J N.copies.card start = output (∑ i, N.D (N.L.label i))
  above : divided J (N.copies.card+1) start = 0

attribute [instance] StableSide.add StableSide.scalars

namespace StableSide
variable {N : ScalarDatum S} (A : StableSide N)

def finish : A.V := A.output (N.M.packetVector 0)

theorem highest : divided A.J N.copies.card A.start = N.ε • A.finish := by
  rw [A.top, N.stable.stable, map_smul]
  rfl

end StableSide

/-- A bilinear transfer on spaces containing the successive ranks. Source
transfer uses the full weighted vector. Target transfer need only be given
on tests on the prescribed component. -/
structure JacquetDiagram (S : Spectrum.{u,v,w,g,r} C) {P Q : Parameter C}
    (L : S.PacketAt P) (M : S.PacketAt Q) (D : S.Irr P.group → S.Irr Q.group →₀ ℂ)
    (copies : Finset P.I) (x : A P.I) (y : A Q.I)
    (N T : ScalarDatum.{u,v,w,i,g,r,o} S) where
  negative : N.copies.card = (copies.filter fun j => x j ≠ 0).card
  positive : T.copies.card = (copies.filter fun j => x j = 0).card
  first : StableSide.{u,v,w,i,g,r,o,t} N
  second : StableSide.{u,v,w,i,g,r,o,t} T
  W : Type t
  [add : AddCommGroup W]
  [scalars : Module ℂ W]
  J : Module.End ℂ W
  input : S.Irr P.group → W
  output : W →ₗ[ℂ] (S.Irr Q.group →₀ ℂ)
  derivative : ∀ i, output (divided J copies.card (input (L.label i))) = D (L.label i)
  transfer : first.V →ₗ[ℂ] second.V →ₗ[ℂ] W
  compatible : DividedTransfer.Compatible first.J second.J J transfer
  source : transfer first.start second.start =
    ∑ i, L.pairing i (P.family.centralRelations.mkQ x) • input (L.label i)
  target : ∀ f, S.Support Q (y + Q.sArthur) f →
    S.realize Q.group (output (transfer first.finish second.finish)) f =
      (↑(C.kind Q.group).index : ℂ) * S.distribution Q M (y + Q.sArthur) f

attribute [instance] JacquetDiagram.add JacquetDiagram.scalars

namespace JacquetDiagram
variable {P Q : Parameter C} {L : S.PacketAt P} {M : S.PacketAt Q}
    {D : S.Irr P.group → S.Irr Q.group →₀ ℂ} {copies : Finset P.I} {x : A P.I} {y : A Q.I}
    {N T : ScalarDatum S} (H : S.JacquetDiagram L M D copies x y N T)
include H

theorem orders : copies.card = N.copies.card + T.copies.card := by
  rw [H.negative, H.positive, add_comm]
  exact (Finset.card_filter_add_card_filter_not (s := copies) (fun j => x j = 0)).symm

theorem comparison : S.SplitComparison L M D copies x y N T := by
  refine ⟨H.negative, H.positive, fun f hf => ?_⟩
  have he : (∑ i, L.pairing i (P.family.centralRelations.mkQ x) • D (L.label i)) =
      H.output (divided H.J copies.card (H.transfer H.first.start H.second.start)) := by
    rw [H.source]
    simp only [map_sum, map_smul, H.derivative]
  have hh := H.compatible.highest H.first.above H.second.above
  rw [H.first.highest, H.second.highest, map_smul H.transfer,
    LinearMap.smul_apply, map_smul,
    smul_smul] at hh
  rw [S.weightedValue_eq, he, H.orders, hh, map_smul, map_smul, Pi.smul_apply, smul_eq_mul,
    H.target f ((S.support_shift Q y f).mpr hf), S.distribution_shift]

end JacquetDiagram
end Spectrum

namespace SignOccurrence
open Langlands.Endoscopy.Parameter Packet.BlockProjection
open Langlands.LocalFactor CommonClosure
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {s : QuadraticWeilLift F E} {R : WeilCatalog C s}
    {X : SignOccurrence.{u,v,w,i,l,g,r,o} R S} {keep : Finset X.param.I} {a : X.param.I → ℕ}

/-- All occurrences of the selected block. -/
def copies (X : SignOccurrence R S) (j : X.param.I) : Finset X.param.I :=
  Finset.univ.filter fun k => X.param.block k = X.param.block j

theorem Discrete.copies (hd : X.Discrete) (j : X.param.I) : X.copies j = {j} := by
  ext k
  simp only [SignOccurrence.copies, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  exact ⟨hd.eq_of_iso k j, fun h => congrArg _ h⟩

/-- Construct the formal derivative identity using the order-one transfer
calculation at each occurrence vector. Discreteness reduces both factor
scalars to the base cases. -/
def PacketDerivative.ofDiagrams (hd : X.Discrete) (B : X.BlockChange keep a)
    {j : X.param.I} (h : X.SingleChange j keep a)
    (M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S B.param)
    (sign : S.Irr B.param.group → ℂ) (D : S.Irr X.param.group → S.Irr B.param.group →₀ ℂ)
    (hs : Function.Injective X.old.pairing) (hm : Function.Bijective M.pairing)
    (hi : LinearIndependent ℂ (S.theta B.param.group))
    (ht : C.kind B.param.group = .evenO → S.TwistComparison X.old M D)
    (hc : ∀ x, ∃ n m : Spectrum.ScalarDatum.{u,v,w,i,g,r,o} S, Nonempty
      (S.JacquetDiagram X.old M D (X.copies j) x (project B.f x) n m)) :
    X.PacketDerivative keep a := by
  refine ofSupported hd B h M sign D hs hm hi ht ?_
  refine Spectrum.supported_of_small (copies := X.copies j) (by simp [hd.copies j]) ?_
  intro x
  obtain ⟨n,m,⟨H⟩⟩ := hc x
  exact ⟨n,m,H.comparison⟩

end SignOccurrence
end Langlands.Endoscopy.ECR
