import Langlands.Endoscopy.ECR.SelectionCount

/-! # Small twisted derivatives from ordinary character counts -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet DerivativeRank MeasureTheory HarmonicAnalysis BaseChange OccurrenceTest
universe a b d e l u v w i g r o t z

variable {H : Type a} {K : Type b} [Group H] [Group K]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [TotallyDisconnectedSpace H] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [LocallyCompactSpace K] [TotallyDisconnectedSpace K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (H × K)] [BorelSpace (H × K)] {ν : Measure (H × K)} [ν.IsHaarMeasure]
    {μ : Measure K} [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    {α : MulAut H} {β : MulAut K} {R : Type d} [AddCommGroup R] [Module ℂ R]
    {τ : Representation ℂ H R} {A : TwistedExtension α τ} {ha : IsAdmissible τ}
    {hi : τ.IsIrreducible} (J : Selector.{a,b,e,e,e,d} β ν μ A ha hi)
    {B : SmoothRep.{0,max a b,e} ℂ (H × K)} (T : TwistedExtension (MulEquiv.prodCongr α β) B.representation)
    (h : B.IsAdmissible) (hf : B.HasFiniteLength) (C : (outerType.{a,b,e} K τ).Counter ν)

namespace Selector

include hf in
/-- An ordinary count of zero annihilates the whole twisted selection. -/
theorem zero_of_count (hc : C.eval (Character.distribution ν B.representation h) = 0) :
    J.eval (twistedDistribution ν B.representation h T.op.toLinearMap) = 0 := by
  obtain ⟨f,p,s⟩ := T.exists_series (B := B) h hf
  rw [J.apply_series s h]
  exact Selection.value_zero _ μ (Selection.absent_of_count A ha hi s h C hc)

include hf in
/-- Vanishing after realization in a common space of twisted characters. -/
theorem reduced_of_count {X : Type*} [AddCommGroup X] [Module ℂ X] {D : Module.End ℂ X} {x : X}
    (ι : Distribution K →ₗ[ℂ] X)
    (expansion : D x = ι (J.eval (twistedDistribution ν B.representation h T.op.toLinearMap)))
    (hc : C.eval (Character.distribution ν B.representation h) = 0) : D x = 0 := by
  rw [expansion, J.zero_of_count T h hf C hc, map_zero]

end Selector

variable {W : Type l} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ K W}
    (V : TwistedExtension β π) (hπ : IsAdmissible π) (hiπ : π.IsIrreducible)
    (D : (middleType.{a,b,e} τ π).Counter ν)
    (hc : C.eval (Character.distribution ν B.representation h) = 1)
    (hd : D.eval (Character.distribution ν B.representation h) ≠ 0)

include hf hiπ hc hd in
/-- Comparison with any extension of the identified middle representation. -/
theorem Selector.signed_of_counts : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
    J.eval (twistedDistribution ν B.representation h T.op.toLinearMap) =
      ε • twistedDistribution μ π hπ V.op.toLinearMap := by
  obtain ⟨f,p,s⟩ := T.exists_series (B := B) h hf
  let m := Selection.singleOfCounts A ha hi s h C hiπ D hc hd
  rw [J.apply_series s h, m.value_eq μ]
  exact TensorPiece.character_signed _ μ A ha hi V hπ hiπ m.outer m.middle

namespace Spectrum.SmallFactor
variable {Λ : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} Λ}
    {P Q : Parameter.{u,v,w,i} Λ} {L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P}
    {M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S Q}
    {U : Type t} {F : Module.End ℕ (U →₀ ℕ)} {src : S.Irr P.group ↪ U} {tgt : S.Irr Q.group ↪ U}
    (Y : StableSubspace.{z,t} F) (start : packet src L ∈ Y.stable) (finish : packet tgt M ∈ Y.stable)

/-- Order one from the full twisted character and two ordinary tests, without
input of a series, a distinguished summand, or a sign. -/
def ofCounts (copies : Finset P.I) (hk : copies.card = 1) (hm : M.MultiplicityFree) (j : M.Occ)
    (ι : Distribution K →ₗ[ℂ] Y.W)
    (target : Y.T ⟨packet tgt M, finish⟩ = ι (twistedDistribution μ π hπ V.op.toLinearMap))
    (expansion : Y.K (Y.T ⟨packet src L, start⟩) =
      ι (J.eval (twistedDistribution ν B.representation h T.op.toLinearMap)))
    (hz : Y.K (Y.T ⟨packet tgt M, finish⟩) = 0) : SmallFactor.{u,v,w,i,g,r,o,t,z} S := by
  let f := (T.exists_series (B := B) h hf).choose
  have s := (T.exists_series (B := B) h hf).choose_spec.choose_spec
  let m := Selection.singleOfCounts A ha hi s h C hiπ D hc hd
  exact ofPieces Y start μ finish copies hk hm j (Selection.ofFixed A ha hi f) m V hπ hiπ ι target
    (expansion.trans (congrArg ι (J.apply_series s h))) hz

end Spectrum.SmallFactor
end Langlands.Endoscopy.ECR
