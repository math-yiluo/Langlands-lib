import Langlands.Endoscopy.Classification.ResidualDescent
import Langlands.Endoscopy.CoTempered.OrderedResidual
import Langlands.Endoscopy.Generic.TableInductionProof

/-! # Descent of ordered matching sums by orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet Packet.BlockProjection ECR.Parabolic CoTempered CoTempered.OrderedResidual
open scoped Classical
universe u v w i g r o a l

namespace Transfers.OrderedCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {s : A (B.P x).I} (Y : D.OrderedCuts x s)

/-- The product test before transporting the two factors to their packet keys. -/
abbrev splitTensor (h : (D.E x s).Tests) : SchwartzBruhat (splitPoints D x s) :=
  SchwartzBruhat.tensor h.1.val h.2.val

abbrev sourceVector (f : B.S.Test (B.P x).group) : Y.groupOrbits.Regular → ℂ :=
  fun δ => source Y δ f

abbrev targetVector (h : (D.E x s).Tests) : Y.groupOrbits.Regular → ℂ :=
  fun δ => target Y δ (splitTensor h)

/-- A finite sum of connected tensors is connected, including the empty sum. -/
theorem connected_sum {n : ℕ} (h : Fin n → (D.E x s).Tests) :
    Connected D x s (∑ j, splitTensor (h j)) := by
  intro z hz
  have nz : ∃ j, splitTensor (h j) z ≠ 0 := by
    by_contra! hn
    apply hz
    simp only [Submodule.coe_sum, Finset.sum_apply, hn, Finset.sum_const_zero]
  obtain ⟨j,hj⟩ := nz
  change (h j).1.val.val z.1 * (h j).2.val.val z.2 ≠ 0 at hj
  exact ⟨of_not_not fun e => hj (by rw [(h j).1.property _ e, zero_mul]),
    of_not_not fun e => hj (by rw [(h j).2.property _ e, mul_zero])⟩

/-- Match a whole sum by comparing the orbital vectors. The separate tensors
need not be transfers of any individual source tests. -/
theorem matchesSum_iff (geo : Geometry Y) {f : B.S.Test (B.P x).group}
    (hf : B.S.Support (B.P x) s f) {n : ℕ} (h : Fin n → (D.E x s).Tests) :
    MatchesSum (D.E x s) f h ↔ Y.sourceVector f = ∑ j, Y.targetVector (h j) := by
  have e : (∑ j, splitTensor (h j)).val = ∑ j, B.S.tensor (h j).1 (h j).2 := by
    rw [Submodule.coe_sum]
    rfl
  rw [MatchesSum, ← e, geo.realizes f hf _ (connected_sum h)]
  change (∀ δ, source Y δ f = target Y δ (∑ j, splitTensor (h j))) ↔ _
  simp only [map_sum, funext_iff, Finset.sum_apply, sourceVector, targetVector]

end Transfers.OrderedCuts

open Transfers
namespace ProperInduction.MatrixChart
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    (C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P)
    (D : B.Transfers.{u,v,w,i,g,max g r,o,a})

/-- At the padded and residual representatives, contraction on the ambient
group and descent of a pure tensor give the same linear transformation on
orbital values. Only its action on the indicated vectors matters. -/
structure OrbitMap (s : A (B.P p.residual).I) where
  large : D.OrderedCuts x (pad p.keep s)
  small : D.OrderedCuts p.residual s
  upper : Geometry large
  lower : Geometry small
  factors : Factors.{u,v,w,i,g,max (g+1) (r+1),o,a,g,l} C.data
    (D.E p.residual s) (D.E x (pad p.keep s))
  send : (D.E x (pad p.keep s)).Tests → (D.E p.residual s).Tests
  linked : ∀ h, factors.Linked h (send h)
  descend : (large.groupOrbits.Regular → ℂ) →ₗ[ℂ] (small.groupOrbits.Regular → ℂ)
  ambient : ∀ f, B.S.Support (B.P x) (pad p.keep s) f →
    small.sourceVector (C.residualMap f) = descend (large.sourceVector f)
  pair : ∀ h, small.targetVector (send h) = descend (large.targetVector h)

namespace OrbitMap
variable {C D} {s : A (B.P p.residual).I} (M : C.OrbitMap D s)

/-- Matching commutes with the GL contraction on the supported tests. -/
theorem matches_sum {f : B.S.Test (B.P x).group} (hf : B.S.Support (B.P x) (pad p.keep s) f)
    {n : ℕ} {h : Fin n → (D.E x (pad p.keep s)).Tests}
    (hm : MatchesSum (D.E x (pad p.keep s)) f h) :
    MatchesSum (D.E p.residual s) (C.residualMap f) (fun j => M.send (h j)) := by
  rw [M.small.matchesSum_iff M.lower (C.residual_support hf), M.ambient f hf,
    (M.large.matchesSum_iff M.upper hf h).mp hm, map_sum]
  exact Finset.sum_congr rfl fun j _ => (M.pair (h j)).symm

end OrbitMap

/-- Ordered smooth transfer at the large group supplies the sum. On the small
group use product transfer on that particular descended sum. -/
theorem linkedTests_of_orbits
    (ord : OrderedResidualStatement.{u,v,w,i,g,max g r,o,a})
    (image : OrderedImageStatement.{u,v,w,i,g,max g r,o,a})
    (lift : OrderedLiftingStatement.{u,v,w,i,g,max g r,o,a})
    (hx : D.ECR2 x) (hy : D.ECR2 p.residual)
    (M : ∀ s, Nonempty (C.OrbitMap D s)) : C.LinkedTests D := by
  intro s
  obtain ⟨m⟩ := M s
  obtain ⟨_,upper⟩ := ord image lift m.large m.upper (hx _)
  obtain ⟨lower,_⟩ := ord image lift m.small m.lower (hy _)
  refine ⟨m.factors, fun f hf => ?_⟩
  obtain ⟨n,h,hm,hrel,_⟩ := upper.transfer f hf
  exact ⟨n,h,fun j => m.send (h j),hm,m.matches_sum hf hm,fun j => m.linked (h j),
    fun hn => ⟨hrel hn, lower.tensorRelation n⟩⟩

end ProperInduction.MatrixChart
end Langlands.Endoscopy.Classification.PacketTable
