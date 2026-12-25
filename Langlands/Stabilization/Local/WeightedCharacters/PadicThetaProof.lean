import Langlands.Stabilization.Local.WeightedCharacters.PadicTheta
import Langlands.Endoscopy.SimultaneousTransfer.RowRestrictionProof

/-! # Reading the conditional compact theta comparison one height at a time -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer Classical MeasureTheory
open Spectral Chamber Schwartz GMFamily

universe u v w k r i b e z j d

lemma slice_eval (M : LeviChart.{u,b,v}) (x : M.orb.almost.Q) (y : M.A) (a : M.Index) :
    M.orb.compact.eval a (M.orb.component y x) =
      HeightChart.point y (M.orb.ht a) * M.orb.almost.eval a x := by
  obtain ⟨f, rfl⟩ := M.orb.almost.kernel.mkQ_surjective x
  change M.orb.value a (M.height.slice y f) =
    HeightChart.point y (M.orb.ht a) * M.orb.value a (M.height.slice (M.orb.ht a) f)
  by_cases h : M.orb.ht a = y
  · simp [h, HeightChart.point]
  have he : M.height.compactCut (HeightChart.point y) (M.height.slice y f) = M.height.slice y f := by
    apply Subtype.ext
    funext g
    change HeightChart.point y (M.height.height g) *
      (HeightChart.point y (M.height.height g) * f.val g) = HeightChart.point y (M.height.height g) * f.val g
    by_cases hg : M.height.height g = y <;> simp [HeightChart.point, hg]
  rw [← he, M.orb.atHeight]
  simp [HeightChart.point, h]

lemma transfer_slice {M : LeviChart.{u,b,v}} {Δ : Diagram.{u,v,w}} (P : TransferChart.{u,b,v,w,w} M Δ)
    (x : M.orb.almost.Q) (y : M.A) (p : Δ.E) (a : (P.rows p).regular) :
    (Δ.stable (Δ.top p)).eval a.val (P.transfer x y p) = HeightChart.point y (P.ht p a.val) *
      Finsupp.linearCombination ℂ M.orb.almost.eval ((P.rows p).coeff a) x := by
  refine ((P.matched p).eval_apply a (M.orb.component y x)).trans ?_
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [slice_eval, P.height p a i hi, mul_left_comm]

namespace PadicInterval

variable {W : Type k} [Group W] [TopologicalSpace W]
    {H : LocalComparison.{u,v,w,k,r,i} W} {G : H.Geometry} {l : H.Λ}
    (A : PadicInterval.{u,v,w,k,r,i,b} G l)

lemma stabilized (h : G.Stabilized) : A.D.Stabilized := by
  intro a f
  rw [A.ordinary, A.endoscopic, h l ⊤ le_top a.val a.property]

lemma matches_of_theta_eq (B : A.Assembly) (h : A.D.θE ⊥ = A.D.θ ⊥) (t : ↥(H.P.lower l)) : H.Matches l t := by
  refine ⟨B.determines t, ?_⟩
  intro a
  have hx : A.levi (A.D.θ ⊥ (A.ambient.symm H.f)) = H.x l := by
    rw [A.theta, LinearEquiv.apply_symm_apply]
    rfl
  refine (B.first t a).trans ?_
  rw [← B.realizes, h, transfer_slice, B.coeff, ← hx]
  simp only [HeightChart.point, ite_true, one_mul, Finsupp.linearCombination_apply,
    Finsupp.sum_embDomain]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply,
    Equiv.coe_toEmbedding, A.orbital]

end PadicInterval

theorem padicTheta : PadicThetaStatement.{u,v,w,k,r,i,b,e,z,j,d} := by
  refine ⟨transfer_slice, ?_⟩
  intro compare compact sep W _ _ H G A hC hB h l t
  obtain ⟨C⟩ := hC l
  obtain ⟨B⟩ := hB l
  refine (A l).matches_of_theta_eq B ?_ t
  exact (compare compact sep (A l).D C.U C.supp C.support C.symmetry C.full C.σ C.ω
    C.partition C.descent C.tr C.elliptic ((A l).stabilized h)).1

end Langlands.Stabilization.Local.WeightedCharacters
