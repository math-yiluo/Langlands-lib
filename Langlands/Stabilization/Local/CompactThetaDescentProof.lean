import Langlands.Stabilization.Local.CompactThetaDescent
import Langlands.Stabilization.Local.CompactThetaTransportProof
import Langlands.LinearAlgebra.GMFamilyDescentVolume

/-! # Comparison of descent sections and descent of compact theta -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.CompactSystem.DescentGeometry
open Endoscopy.SimultaneousTransfer Weighted GMFamily

universe u v w t r s z

variable {ι : Type w} [PartialOrder ι] {κ : Type r} [PartialOrder κ]
    {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : DescentGeometry ι κ E)

private theorem descent_nonneg (a b c d : Submodule ℝ E) : 0 ≤ descentD a b c d := by
  unfold descentD dDescent measureFactor
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

private theorem product_nonneg (G L : ι) (K H : κ) : 0 ≤ S.d L K * S.innerD G L K H := by
  apply mul_nonneg
  · unfold d
    split
    · exact descent_nonneg ..
    · exact le_rfl
  · unfold innerD
    split
    · exact descent_nonneg ..
    · exact le_rfl

private theorem point_mem (G L : ι) (K : κ) (hd : S.d L K ≠ 0) :
    S.innerPoint G L K ∈ S.b K ⊓ (S.b (S.j L))ᗮ ∧
    S.innerPoint G L K - S.ξ G ∈ S.m ⊓ (S.b (S.j L))ᗮ := by
  unfold d at hd
  split at hd
  next hk =>
    have h := (existsUnique_descentPoint (S.le_m L) S.sub (S.anti hk) (S.le_m' K)
      hd (S.mem G)).exists
    unfold innerPoint
    rw [dite_eq_left h]
    exact h.choose_spec
  next => exact (hd rfl).elim

variable [Fintype ι] (hlaw : S.ProductLaw)

include hlaw in
private theorem sections_eq (G L : ι) (K H : κ) (h : S.d L K * S.innerD G L K H ≠ 0) :
    S.innerQ G L K H = S.Q G H := by
  have hd := left_ne_zero_of_mul h
  have hi := right_ne_zero_of_mul h
  have hx := S.point_mem G L K hd
  have hle : L ≤ G ∧ K ≤ S.j L ∧ K ≤ H ∧ H ≤ S.j G := by
    by_contra hh
    exact hi (ite_eq_right hh)
  have hpos : 0 < S.d G H := by
    rw [← hlaw G K H hle.2.2.1]
    exact sum_pos' (fun l _ => S.product_nonneg G l K H)
      ⟨L, mem_univ _, lt_of_le_of_ne (S.product_nonneg G L K H) h.symm⟩
  have hgl := S.anti (S.j.monotone hle.1)
  have hgh := S.anti hle.2.2.2
  have hg := existsUnique_descentPoint (S.le_m G) S.sub hgh (S.le_m' H)
    (show descentD _ _ _ _ ≠ 0 by simpa only [d, ite_eq_left hle.2.2.2] using hpos.ne') (S.mem G)
  rw [innerD, ite_eq_left hle] at hi
  have hinner := (existsUnique_descentPoint hgl (S.anti hle.2.1) hgh
    (S.anti hle.2.2.1) hi hx.1).exists
  have houter := hg.exists
  have hp := hinner.choose_spec
  have hm : hinner.choose - S.ξ G ∈ S.m ⊓ (S.b (S.j G))ᗮ := by
    rw [← sub_add_sub_cancel hinner.choose (S.innerPoint G L K) (S.ξ G)]
    exact Submodule.add_mem _ ⟨S.le_m L hp.2.1, hp.2.2⟩
      ⟨hx.2.1, Submodule.orthogonal_le hgl hx.2.2⟩
  unfold innerQ Q descentSection
  rw [dite_eq_left hinner, dite_eq_left houter, hg.unique ⟨hp.1, hm⟩ houter.choose_spec]

variable [Fintype κ] {A : ι → Tests.{u,v}} {B : κ → Tests.{u,v}}
    (C : CompactSystem A) (D : CompactSystem B)
    (ct : ∀ L K, (A L).Q →ₗ[ℂ] (B K).Q)
    (test : ∀ G H, Finset E → (A G).Test →ₗ[ℂ] (B H).Test)

include hlaw in
private theorem expand_term (hc : S.CompactDescent C D ct test) (G L : ι) (K : κ)
    (f : (A G).Test) :
    (S.d L K : ℂ) • ct L K (C.cφ L G f) = ∑ H, ((S.d L K * S.innerD G L K H : ℝ) : ℂ) •
      D.cφ K H (test G H (S.Q G H) f) := by
  by_cases h : L ≤ G
  · by_cases hd : S.d L K = 0
    · simp [hd]
    rw [hc G L K h hd f, Finset.smul_sum]
    refine sum_congr rfl fun H _ => ?_
    rw [smul_smul, ← Complex.ofReal_mul]
    by_cases ha : S.d L K * S.innerD G L K H = 0
    · simp [ha]
    rw [S.sections_eq hlaw G L K H ha]
  · simp [C.off L G h, innerD, h]

include hlaw in
private theorem matrix_change (hc : S.CompactDescent C D ct test) :
    C.MatrixChange D (fun L K => (S.d L K : ℂ) • ct L K)
      (fun G H => (S.d G H : ℂ) • test G H (S.Q G H)) := by
  intro G K f
  simp only [LinearMap.smul_apply, S.expand_term hlaw C D ct test hc, map_smul]
  rw [sum_comm]
  refine sum_congr rfl fun H _ => ?_
  by_cases h : K ≤ H
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hlaw G K H h]
  · simp [D.off K H h]

theorem compactThetaDescent : CompactThetaDescentStatement.{u,v,w,t,r,s,z} := by
  intro ι _ _ κ _ _ E _ _ _ S hlaw
  refine ⟨S.sections_eq hlaw, ?_⟩
  intro A B C D V _ _ W _ _ φ ψ θ η hθ hη p ct test hp hc
  let q := fun G H => (S.d G H : ℂ) • test G H (S.Q G H)
  have hq : OrdinaryChange φ ψ p q := by
    intro G f
    simpa only [q, LinearMap.smul_apply, map_smul] using hp G f
  have ht := (compactThetaTransport.{u,v,w,t,r,s}.1 C D φ ψ θ η hθ hη p q hq).1 _
    (S.matrix_change hlaw C D ct test hc)
  intro G x
  simpa only [LinearMap.smul_apply, map_smul] using ht G x

end Langlands.Stabilization.Local.CompactSystem.DescentGeometry
