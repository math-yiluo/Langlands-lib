import Langlands.Endoscopy.Classification.RepresentativeExchange

/-! # Provisional values from ordered orbital vectors and twisted traces -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.OrderedCuts
open HarmonicAnalysis Packet SimultaneousTransfer CoTempered CoTempered.OrderedResidual ECR.Parabolic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u v w i g r o a b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {s : A (B.P x).I}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} (Y : D.OrderedCuts x s)
    (f : B.S.Test (B.P x).group)

/-- A sum of factor tests with the prescribed regular orbital vector and
specified principal GL preimages on both sides. -/
structure GLSum where
  n : ℕ
  pair : Fin n → (D.E x s).Tests
  vector : Y.sourceVector f = ∑ j, Y.targetVector (pair j)
  pos : Fin n → SchwartzBruhat (D.gl (D.choice x s).pos.key).glGroup.X
  neg : Fin n → SchwartzBruhat (D.gl (D.choice x s).neg.key).glGroup.X
  left : ∀ j, let P := (D.choice x s).pos
    (D.L P.key).matching (D.L P.key).principal (pos j) (P.atKey rfl (pair j).1)
  right : ∀ j, let N := (D.choice x s).neg
    (D.L N.key).matching (D.L N.key).principal (neg j) (N.atKey rfl (pair j).2)

/-- The GL expression only uses the prescribed extensions. -/
def GLSum.trace {Y : D.OrderedCuts x s} {f : B.S.Test (B.P x).group} (p : Y.GLSum f) : ℂ :=
  ∑ j, (D.L (D.choice x s).pos.key).extendedTheta (p.pos j) *
    (D.L (D.choice x s).neg.key).extendedTheta (p.neg j)

/-- When no presentation exists this extension is zero. On supported tests
with a generating chart the presentation exists. -/
def glValue : ℂ := if h : Nonempty (Y.GLSum f) then (Classical.choice h).trace else 0

variable {Y f}

theorem PrincipalSum.glSum (h : Y.PrincipalSum f) : Nonempty (Y.GLSum f) := by
  obtain ⟨n,t,ht,ha⟩ := h
  choose p hp using fun j ↦ (ha j).1
  choose q hq using fun j ↦ (ha j).2
  exact ⟨⟨n,t,ht,p,q,hp,hq⟩⟩

theorem glSum_of_generated (geo : Geometry Y)
    (A : ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s) (hg : A.Generated)
    (hf : B.S.Support (B.P x) s f) : Nonempty (Y.GLSum f) := by
  have hr : Y.Realizes := by
    intro t ht k
    have e := Y.matchesSum_iff geo ht (fun _ : Fin 1 ↦ k)
    rw [MatchesSum, Fin.sum_univ_one, Fin.sum_univ_one, funext_iff] at e
    simp_rw [Y.targetVector_eq] at e
    exact e
  exact (PrincipalSum.of_image A hr hg hf).glSum

variable (hp : D.ECR1 (D.choice x s).pos.key) (hn : D.ECR1 (D.choice x s).neg.key)
include hp hn

theorem GLSum.trace_eq (p : Y.GLSum f) : p.trace = ∑ j, (D.E x s).value (p.pair j) := by
  let P := (D.choice x s).pos
  let N := (D.choice x s).neg
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrArg₂ (· * ·)
    ((D.stableAt P.key P.eq hp).ecr (p.pos j) (p.pair j).1 (p.left j))
    ((D.stableAt N.key N.eq hn).ecr (p.neg j) (p.pair j).2 (p.right j))

theorem KernelRows.glValue_sum (h : Y.KernelRows) (hex : Nonempty (Y.GLSum f))
    {n : ℕ} (t : Fin n → (D.E x s).Tests) (ht : Y.sourceVector f = ∑ j, Y.targetVector (t j)) :
    Y.glValue f = ∑ j, (D.E x s).value (t j) := by
  rw [glValue, dite_eq_left hex, GLSum.trace_eq hp hn]
  exact h.sum_eq hp hn _ t ((Classical.choice hex).vector.symm.trans ht)

theorem KernelRows.glValue_zero (h : Y.KernelRows) (hf : Y.sourceVector f = 0) :
    Y.glValue f = 0 := by
  by_cases hex : Nonempty (Y.GLSum f)
  · simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
      h.glValue_sum hp hn hex (n := 0) Fin.elim0 (by simpa using hf)
  · exact dite_eq_right hex

theorem KernelRows.glValue_pair (h : Y.KernelRows) (geo : Geometry Y)
    (A : ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s) (hg : A.Generated)
    (hf : B.S.Support (B.P x) s f) {t : (D.E x s).Tests} (ht : (D.E x s).Matches f t) :
    Y.glValue f = (D.E x s).value t := by
  have he := (Y.matchesSum_iff geo hf (fun _ : Fin 1 ↦ t)).mp
    (by rw [MatchesSum, Fin.sum_univ_one]; exact ht)
  simpa only [Fin.sum_univ_one] using
    h.glValue_sum hp hn (glSum_of_generated geo A hg hf) (fun _ : Fin 1 ↦ t) he

end Langlands.Endoscopy.Classification.PacketTable.Transfers.OrderedCuts
