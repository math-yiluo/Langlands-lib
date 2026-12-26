import Langlands.Stabilization.Local.CompactTheta

/-! # Descent of compact theta by cancellation of proper parabolics -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.CompactSystem
open Endoscopy.SimultaneousTransfer

universe u v w t r

variable {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}}
    (C : CompactSystem A) {V : Type t} [AddCommGroup V] [Module ℂ V]
    (φ : ∀ G, (A G).Test →ₗ[ℂ] V)

private def residual (θ : Row A V) (G : ι) : (A G).Test →ₗ[ℂ] V :=
  φ G - ∑ L ∈ univ.filter (· < G), (θ L).comp (C.cφ L G)

private theorem residual_apply (θ : Row A V) (G : ι) (f : (A G).Test) :
    C.residual φ θ G f = φ G f - ∑ L ∈ univ.filter (· < G), θ L (C.cφ L G f) := by
  simp only [residual, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply]

private theorem sum_diagonal (θ : Row A V) (G : ι) (f : (A G).Test) :
    ∑ L, θ L (C.cφ L G f) = θ G ((A G).classOf f) +
      ∑ L ∈ univ.filter (· < G), θ L (C.cφ L G f) := by
  have h := sum_subset (f := fun L => θ L (C.cφ L G f))
    (subset_univ (insert G (univ.filter (· < G)))) (by
      intro L _ hL
      have h : ¬ L ≤ G := fun le => hL (by
        rcases le.eq_or_lt with e | lt
        · exact mem_insert.mpr (Or.inl e)
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, lt⟩))
      rw [C.off L G h, LinearMap.zero_apply, map_zero])
  rw [← h, sum_insert (by simp), C.diag]

private theorem recursion_iff (θ : Row A V) : C.Recursion φ θ ↔ C.Expansion φ θ := by
  unfold Recursion Expansion
  simp only [sum_diagonal, eq_sub_iff_add_eq, eq_comm (a := φ _ _)]

private theorem unique_row (θ θ' : Row A V) (h : C.Recursion φ θ) (h' : C.Recursion φ θ') :
    θ = θ' := by
  funext G
  induction G using (wellFounded_lt (α := ι)).induction with
  | h G ih =>
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := (A G).kernel.mkQ_surjective x
    change θ G ((A G).classOf f) = θ' G ((A G).classOf f)
    rw [h, h']
    congr 1
    exact sum_congr rfl fun L hL => by rw [ih L (mem_filter.mp hL).2]

private theorem theta_eq (G : ι) (x : (A G).Q) :
    C.compactTheta φ G x = C.residual φ (C.compactTheta φ) G (representative (A G) x) := by
  unfold compactTheta
  rw [WellFounded.fix_eq]
  unfold step residual
  rw [sum_filter]
  simp only [dite_eq_ite, LinearMap.comp_apply]

variable {Y : ι → Type r} (δ : ∀ G, Y G → Module.End ℂ (A G).Test)
    (q : ∀ G, Y G → ∀ K, (A G).Test →ₗ[ℂ] (A K).Test)

private theorem cancel_proper (hc : C.Conjugation φ δ q) (θ : Row A V) (G : ι)
    (ih : ∀ K, K < G → ∀ f, φ K f = ∑ L, θ L (C.cφ L K f)) (y : Y G) (f : (A G).Test) :
    C.residual φ θ G (δ G y f) = 0 := by
  rw [residual_apply, sub_eq_zero, (hc G y f).1]
  symm
  calc
    _ = ∑ L ∈ univ.filter (· < G), ∑ K ∈ univ.filter (· < G), θ L (C.cφ L K (q G y K f)) := by
      refine sum_congr rfl fun L hL => ?_
      rw [(hc G y f).2 L (mem_filter.mp hL).2, map_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun K hK => ?_
      have hk := (mem_filter.mp hK).2
      rw [ih K hk]
      refine sum_subset (subset_univ _) fun L _ hL => ?_
      have h : ¬ L ≤ K := fun le => hL (mem_filter.mpr ⟨mem_univ _, le.trans_lt hk⟩)
      rw [C.off L K h, LinearMap.zero_apply, map_zero]

private theorem expansion_theta (hd : Density (A := A) δ) (hc : C.Conjugation φ δ q) :
    C.Expansion φ (C.compactTheta φ) := by
  intro G
  induction G using (wellFounded_lt (α := ι)).induction with
  | h G ih =>
    let R := C.residual φ (C.compactTheta φ) G
    have hker : (A G).kernel ≤ LinearMap.ker R := by
      refine (hd G).trans (iSup_le fun y => ?_)
      rintro _ ⟨f, rfl⟩
      exact C.cancel_proper φ δ q hc _ G ih y f
    intro f
    have hrep : (A G).classOf (representative (A G) ((A G).classOf f)) = (A G).classOf f :=
      DFunLike.congr_fun ((A G).classOf.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr (A G).kernel.mkQ_surjective)).choose_spec ((A G).classOf f)
    have hR : R (representative (A G) ((A G).classOf f)) = R f :=
      congrArg ((A G).kernel.liftQ R hker) hrep
    unfold R at hR
    rw [sum_diagonal, theta_eq, hR, residual_apply,
      sub_add_cancel]

theorem compactThetaStatement : CompactThetaStatement.{u,v,w,t,r} := by
  intro ι _ _ A C V _ _ φ
  refine ⟨C.recursion_iff φ, C.unique_row φ, ?_⟩
  intro Y δ q hd hc
  have he := C.expansion_theta φ δ q hd hc
  have hr := (C.recursion_iff φ _).mpr he
  refine ⟨hr, fun G y f => ?_⟩
  rw [hr, ← residual_apply]
  exact C.cancel_proper φ δ q hc _ G (fun K _ => he K) y f

end Langlands.Stabilization.Local.CompactSystem
