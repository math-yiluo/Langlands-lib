import Langlands.Stabilization.Local.StableTheta

/-! # Recursion on stable orbital quotients -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.StableSystem
open Endoscopy.SimultaneousTransfer CompactSystem

universe u v w r t k

variable {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) {V : Type t} [AddCommGroup V] [Module ℂ V]
    (base : Row A V)

theorem proj_lift (G : ι) (x : (B G).Q) : S.proj G (S.lift G x) = x :=
  LinearMap.congr_fun ((S.proj G).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (S.onto G))).choose_spec x

theorem subtract_apply (G : ι) (x : (A G).Q) :
    S.subtract base G x = base G x - ∑ s : S.Proper G,
      S.coeff G s • S.stable base (S.child G s) (S.transfer G s x) := by
  unfold subtract
  rw [WellFounded.fix_eq]
  simp only [step, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, stable, subtract]

theorem descends_iff (G : ι) : S.Descends base G ↔
    ∀ x, S.stable base G (S.proj G x) = S.subtract base G x := by
  constructor
  · intro h x
    have hker : S.lift G (S.proj G x) - x ∈ LinearMap.ker (S.proj G) := by
      rw [LinearMap.mem_ker, map_sub, proj_lift, sub_self]
    have heq := LinearMap.mem_ker.mp (h hker)
    rw [map_sub, sub_eq_zero] at heq
    exact heq
  · intro h x hx
    rw [LinearMap.mem_ker, ← h x, LinearMap.mem_ker.mp hx, map_zero]

theorem subtract_of_lower (G : ι) (h : ∀ s, S.Descends base (S.child G s))
    (x : (A G).Q) (y : ∀ s, (A (S.child G s)).Q)
    (hy : ∀ s, S.proj (S.child G s) (y s) = S.transfer G s x) :
    S.subtract base G x = base G x - ∑ s : S.Proper G,
      S.coeff G s • S.subtract base (S.child G s) (y s) := by
  rw [subtract_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hy s, (S.descends_iff base _).mp (h s)]

theorem formula_iff (F : Row B V) : S.Formula base F ↔
    (∀ G, S.Descends base G) ∧ F = S.stable base := by
  constructor
  · intro h
    have hpull : ∀ G x, F G (S.proj G x) = S.subtract base G x := by
      intro G
      induction G using (measure S.dim).wf.induction with
      | h G ih =>
        intro x
        rw [h, subtract_apply]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        have e := ih (S.child G s) (S.smaller G s) (S.lift (S.child G s) (S.transfer G s x))
        rw [proj_lift] at e
        rw [e]
        rfl
    have he : F = S.stable base := by
      funext G
      apply LinearMap.ext
      intro x
      have e := hpull G (S.lift G x)
      rw [proj_lift] at e
      exact e
    rw [he] at hpull
    exact ⟨fun G => (S.descends_iff base G).mpr (hpull G), he⟩
  · rintro ⟨h, rfl⟩ G x
    rw [(S.descends_iff base G).mp (h G), subtract_apply]

theorem stableThetaStatement : StableThetaStatement.{u,v,w,r,t,k} := by
  intro ι A B W _ _ S V _ _ base
  exact ⟨S.subtract_apply base, S.descends_iff base, S.subtract_of_lower base, S.formula_iff base⟩

end Langlands.Stabilization.Local.StableSystem
