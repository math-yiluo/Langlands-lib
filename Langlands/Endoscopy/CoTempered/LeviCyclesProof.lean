import Langlands.Endoscopy.CoTempered.LeviCycles
import Langlands.Endoscopy.CoTempered.LeviProductProof
import Langlands.Endoscopy.CoTempered.SignedGLTestProof
import Langlands.Endoscopy.Tempered.CycleFactorTransferProof
import Langlands.Endoscopy.Tempered.LeviProductTransferProof

/-! # From the orbit formulas to a matched nonzero Levi test -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis BaseChange Tempered MeasureTheory
open scoped Classical
universe u v w i g r o a d b

namespace LeviCycles
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x} {U : R.linear.Twists p}
    {w : p.Weyl} {F : R.LeviFactors p} {s : A (B.P p.residual).I} {ε : (B.group p.residual).X}

set_option maxHeartbeats 1800000 in
private theorem transferOne (F : R.LeviFactors p) (T : Blocks.{u,v,w,i,g,r,o,d,b} U w)
    (f : SignedGLTest.Tests R.linear) (j : Fin T.C.n) :
    ∃ y : SchwartzBruhat (T.Y j).X,
      (∀ γ, T.O.factorSum j γ (T.cycleTest f j) = T.E.factorSum j γ y) ∧
      T.S j y = SignedGLTest.single U f (p.gl (T.C.pos ⟨j,0⟩)) (T.C.m j) (T.C.sign j) := by
  let c := p.gl (T.C.pos ⟨j,0⟩)
  let := F.countGL (T.C.pos ⟨j,0⟩)
  refine cycleFactorTransfer T.O T.E j (T.cont j) (R.linear.group (B.C.dim c)).haar
    (wrap U c (T.C.sign j)) (T.transfer j).1 (T.C.m j) (T.α j)
    (single U c (T.C.sign j)) (T.S j) (T.transfer j).2 (T.cycleTest f j) _ ?_
  apply Submodule.subset_span
  refine ⟨fun _ => f c, ?_, rfl⟩
  ext y
  change SchwartzBruhat.piTensor (fun _ : Fin (T.C.m j + 1) => f c) (T.α j ((T.α j).symm y)) =
    SchwartzBruhat.piTensor (fun _ : Fin (T.C.m j + 1) => f c) y
  rw [ContinuousMulEquiv.apply_symm_apply]

set_option maxHeartbeats 1800000 in
private theorem transferGL (F : R.LeviFactors p) (T : Blocks.{u,v,w,i,g,r,o,d,b} U w)
    (f : SignedGLTest.Tests R.linear) :
    ∃ y : ∀ j, SchwartzBruhat (T.Y j).X,
      (∀ γ, T.O.productSum γ (SchwartzBruhat.piTensor (T.cycleTest f)) =
        T.E.productSum γ (SchwartzBruhat.piTensor y)) ∧
      T.stable (T.targetTest y) =
        ∏ j, SignedGLTest.single U f (p.gl (T.C.pos ⟨j,0⟩)) (T.C.m j) (T.C.sign j) := by
  choose y ho hs using transferOne F T f
  refine ⟨y, fun γ => ?_, ?_⟩
  · rw [T.O.productSum_piTensor T.cont, T.E.productSum_piTensor
      (fun j => (continuous_id : Continuous (MonoidHom.id (T.Y j).X)))]
    exact Finset.prod_congr rfl fun j _ => ho j (γ j)
  · exact (T.stable_tensor y).trans (Finset.prod_congr rfl fun j _ => hs j)

namespace Formula
variable (M : Formula.{u,v,w,i,g,r,o,a,d,b} F U w s ε)

private def joint (φ : SchwartzBruhat (R.linear.Levi p))
    (k : LeviProduct.Points D p.residual s M.T.H → ℂ) : Prop :=
  ∃ t : SchwartzBruhat (M.T.H.X × Pair D p.residual s), ⇑t = k ∧ ∀ ξ, M.left ξ φ = M.right ξ t

private theorem total (g : SchwartzBruhat M.T.H.X) {n : ℕ} (k : Fin n → (D.E p.residual s).Tests) :
    ⇑(SchwartzBruhat.tensor g (sumTest D p.residual s k)) =
      fun y => g y.1 * ∑ j, B.S.tensor (k j).1 (k j).2 y.2 := by
  funext y
  rw [SchwartzBruhat.tensor_apply]
  simp only [sumTest, Submodule.coe_sum, Finset.sum_apply]
  rfl

private theorem normalize (φ : SchwartzBruhat (R.linear.Levi p)) (g : SchwartzBruhat M.T.H.X)
    (n : ℕ) (k : Fin n → (D.E p.residual s).Tests)
    (h : M.joint φ (fun y => g y.1 * ∑ j, B.S.tensor (k j).1 (k j).2 y.2)) :
    LeviProduct.pairedTrace F w s ε φ = M.T.stable g * ∑ j, (D.E p.residual s).value (k j) := by
  obtain ⟨t, ht, h⟩ := h
  have he : t = SchwartzBruhat.tensor g (sumTest D p.residual s k) :=
    Subtype.ext (ht.trans (M.total g k).symm)
  subst t
  exact M.normalization φ g n k h

private theorem zero_match (f : SignedGLTest.Tests R.linear)
    (hi : ∀ j y, f (p.gl j) (U.θ (p.gl j) y) = f (p.gl j) y)
    (he : B.C.kind (B.P p.residual).group = .evenO)
    (h : B.S.Test (B.P p.residual).group)
    (hc : B.S.OnComponent ((B.P p.residual).family.det s + 1) h) :
    M.joint (LeviProduct.source (R := R) (p := p) ε (SignedGLTest.tensor p f) h) 0 := by
  have hz (δ) : M.P.left δ h = 0 := by
    rw [← map_zero (M.P.left δ)]
    apply M.P.component he
    intro y hy
    exact hc y (by rw [hy]; simp)
  refine ⟨0, rfl, fun ξ => ?_⟩
  rw [M.source ξ f hi]
  simp only [hz, mul_zero, show (fun _ : (∀ j, M.T.Γ j) × M.P.Δ => (0 : ℂ)) = 0 from rfl,
    map_zero]

include M in
set_option maxHeartbeats 2000000 in
/-- The orbital formulas, signed lifts and involutive twists give matching
data for the Levi product comparison, with one GL test for all residual
tests. -/
theorem matched (hl : R.SignedLifts p U) (hθ : ∀ j, Function.Involutive (U.θ (p.gl j))) :
    Nonempty (LeviProduct.Matching F w s ε U) := by
  obtain ⟨f, z, hi, hf⟩ := signedGLTest F U hl hθ
  have inv (j) := (hi j).2.1
  obtain ⟨y, ho, hs⟩ := transferGL F M.T f
  have htrace := ((hf w).2.2 M.T.C M.T.label M.T.parity).trans hs.symm
  refine ⟨⟨M.T.H, M.T.stable, M.joint, M.normalize, SignedGLTest.tensor p f,
    M.T.targetTest y, htrace, htrace ▸ (hf w).1, ?_, M.zero_match f inv⟩⟩
  intro h hh
  obtain ⟨n, k, hk, hr, hp⟩ := M.P.transfer h hh
  refine ⟨n, k, hk, hr, SchwartzBruhat.tensor (M.T.targetTest y) (sumTest D p.residual s k),
    M.total _ _, fun ξ => ?_⟩
  rw [M.source ξ f inv, M.target]
  exact congrArg (M.Λ ξ) (funext fun q => congrArg₂ (· * ·) (ho q.1) (hp q.2))

end Formula
end LeviCycles

set_option maxHeartbeats 1800000 in
theorem leviCycles : LeviCyclesStatement := by
  intro W _ _ K B D R x p F U hl hθ he hp w s ε hc M
  exact leviProduct R p F U hl he hp w s ε hc (M.matched hl hθ).some

end Langlands.Endoscopy.CoTempered
