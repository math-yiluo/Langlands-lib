import Langlands.Stabilization.Geometric.UnipotentProjection
import Langlands.Stabilization.Geometric.ProjectedRowProof

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t s q

namespace Langlands.Stabilization.Geometric

/-- Evaluate one Levi term of the raw relation at a vector of projection
coordinates `p`. The projection at the larger set is needed only on the
support of the restriction `l`. -/
private theorem project_lifts {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    (Y : A.Enlargement S) {B : Type t} [Fintype B] (p : B → ℂ)
    {C : Type s} [Fintype C] (Q : Y.SplitLifts C) (b ρ : C → ℂ) (ind : C → B → ℂ)
    (l : A.D.Γ → ℂ) (R : A.Z.unramifiedClasses A.V S → ℂ)
    (hY : Y.C.EllipticInputs)
    (hQ : ∀ e, l e ≠ 0 → ∀ k, Q.toUnipotentLifts.ProjectsAt Y.C b (Y.I.product e k))
    (hc : ∀ y, ρ y * (∑ x, ind y x * p x) =
      l (A.D.orbital (Q.original y)) * ((Q.ratio y : ℂ) * R (Q.added y))) :
    (∀ e, l e ≠ 0 → Y.FiniteRow R e) ∧
    (∑ x, (∑ y, b y * ρ y * ind y x) * p x) = ∑ᶠ e, l e * Y.row R e := by
  have h := projectedRow Y Q.original Q.added (fun y => b y * (Q.ratio y : ℂ)) l R hY (by
    intro e he k
    simpa only [Q.factors] using
      (Q.toUnipotentLifts.projectsAt_iff Y.C b (Y.I.product e k)).mp (hQ e he k))
  refine ⟨fun e he => (h.1 e he).1, ?_⟩
  rw [h.2.2]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc
    _ = b y * (ρ y * ∑ x, ind y x * p x) := by simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by rw [hc]; ring

/-- Central projection of the raw unipotent return relation. -/
theorem unipotentProjection : UnipotentProjectionStatement.{u,v,w,r,t,s,q} := by
  intro F _ _ _ A S L X W γ B _ P a C _ Q b ρ ind H _ U d σ j ha hY hZ hQ hU hr hc hj
  let l : A.D.Γ → ℂ := fun e => if e = γ.val then 1 else 0
  have hfull := project_lifts X.full (P.coord γ.val) Q b ρ ind l
    (X.full.P.unramifiedOrbital X.unit) hY (by
      intro e he k
      have heγ : e = γ.val := by
        by_contra hn
        exact he (by simp [l, hn])
      exact heγ.symm ▸ hQ k) hc
  have hsub (i : L.Index) := project_lifts (X.sub i) (P.coord γ.val) (U i)
    (d i) (σ i) (j i) ((L.levi i).resΓ γ.val) (X.r i) (hZ i) (hU i) (hj i)
  refine ⟨hfull.1 γ.val (by simp [l]), fun i => (hsub i).1, ?_⟩
  have hf : (∑ x, (∑ y, b y * ρ y * ind y x) * P.coord γ.val x) = X.fullRow γ.val := by
    rw [hfull.2, finsum_eq_single _ γ.val]
    · simp only [l, ite_true, one_mul]
      rfl
    · intro e he
      simp [l, he]
  unfold DistributionBasis.UnipotentLifts.ProjectsAt at ha
  rw [ha]
  simp only [hr, add_mul, Finset.sum_add_distrib]
  rw [hf]
  apply congrArg (_ + ·)
  let := L.finite
  let := Fintype.ofFinite L.Index
  unfold OrbitalLevis.Level.properRow
  simp only [finsum_eq_sum_of_fintype, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := congrArg (W.ratio i * ·) (hsub i).2
  simpa only [OrbitalLevis.Level.restricted, Finset.mul_sum, Finset.sum_mul, mul_assoc] using hi

end Langlands.Stabilization.Geometric
