import Langlands.Stabilization.Geometric.GeometricLeviExpansion
import Langlands.Stabilization.Geometric.GeometricTraceProof
import Langlands.Stabilization.Geometric.LeviCorrespondenceProof
import Langlands.Stabilization.Geometric.LeviExtensionSumProof
import Langlands.Stabilization.Geometric.LeviDatumRowsProof

/-! # Proof of the proper Levi expansions -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r s

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F]

namespace LeviComparison

variable {G : GlobalKGroup F} {E : Type r} {M : Type u}
    {ι gap : E → ℂ} {a : M → ℂ} {Y : M → LeviRows.{r,u}}
    {V : ∀ j d, (Y j).Index d → ℂ} (H : LeviComparison.{u,r,s} G ι gap a Y V)

private theorem stable_support (hq : G.toMultipleGroup.IsQuasiSplit)
    (hs : ∀ R d, (Function.support fun i => H.D.coeff R d i * H.C.S R d i).Finite) :
    ∀ j d, (Function.support fun i => (Y j).coeff d i * V j d i).Finite := by
  intro j d
  obtain ⟨b, rfl⟩ := (H.rows hq j).datum.surjective d
  refine ((hs (H.labels hq j) b).image ((H.rows hq j).index b)).subset ?_
  intro i hi
  obtain ⟨k, rfl⟩ := ((H.rows hq j).index b).surjective i
  exact ⟨k, by rwa [Function.mem_support, (H.rows hq j).coeff, H.stable], rfl⟩

private theorem stable_sum (hq : G.toMultipleGroup.IsQuasiSplit) :
    (∑ᶠ R, H.D.ratio R * H.D.aggregate R (H.C.S R)) =
      ∑ᶠ j, a j * (Y j).evaluate (V j) := by
  rw [← finsum_comp_equiv (H.labels hq)]
  apply finsum_congr
  intro j
  rw [H.ratio]
  congr 1
  unfold LeviExtensionSum.aggregate LeviRows.evaluate
  rw [← finsum_comp_equiv (H.rows hq j).datum]
  apply finsum_congr
  intro d
  rw [(H.rows hq j).weight, ← finsum_comp_equiv ((H.rows hq j).index d)]
  congr 1
  apply finsum_congr
  intro i
  rw [(H.rows hq j).coeff, H.stable]

end LeviComparison

private theorem compare_levi : LeviComparisonFormula.{u,r,s} := by
  intro F _ _ G E _ M ι gap a Y V H hy
  obtain ⟨H⟩ := H
  obtain ⟨hb, hsum⟩ := leviExtensionSum H.D ι gap H.smaller H.support ⟨H.pairs⟩ H.expansion
  obtain ⟨_, hs, he⟩ := leviCorrespondence H.C a Y H.formula H.vanishing ⟨H.classes⟩ hy hb
  refine ⟨fun hq => H.stable_support hq (hs hq), ?_⟩
  rw [hsum, he]
  split
  · rename_i hq
    rw [H.stable_sum hq]
  · rfl

namespace GeometricLeviExpansion

variable {A : CoefficientCase.{u,v,w,r} F} {L : OrbitalLevis A}
    (X : GeometricLeviExpansion.{u,v,w,r,s} L) (T : GeometricTrace A) (f : A.T.space)

private theorem invariant_eq (h : X.Inputs T f) (hq : A.G.toMultipleGroup.IsQuasiSplit) :
    T.endoscopicDifference f = X.endoscopicSum f := by
  obtain ⟨ha, W, hw, he⟩ := h.2.2.1 hq
  rw [GeometricTrace.endoscopicDifference, (geometricTrace T).2.1 hq,
    CoefficientFamilies.endoscopicForm, ite_eq_left hq, he]
  apply finsum_congr
  intro j
  have hj := (leviDatumRows.2 (X.inner j) _ (h.2.2.2.1 j)).2.2.2 (X.quasiSplit hq j) (ha j)
  rw [hj]
  congr 1
  apply finsum_congr
  intro γ
  apply finsum_congr
  intro hγ
  rw [hw j γ hγ]

private theorem identity_eq (hq : A.G.toMultipleGroup.IsQuasiSplit)
    (hs : X.StableLocal) : X.stableSum f = X.identitySum hq f := by
  apply finsum_congr
  intro j
  congr 1
  unfold LeviRows.evaluate
  let z : (X.rows f j).Datum := .inr ⟨X.quasiSplit hq j⟩
  rw [finsum_eq_single _ z]
  · change (1 : ℂ) * _ = _
    rw [one_mul]
    rfl
  · rintro (e|q) hn
    · apply mul_eq_zero_of_right
      apply finsum_eq_zero_of_forall_eq_zero
      intro i
      change _ * X.S j (.inl e) i f = 0
      rw [hs.2 j e.val i, LinearMap.zero_apply, mul_zero]
    · exact (hn (congrArg Sum.inr (Subsingleton.elim q _))).elim

private theorem identity_null (hq : A.G.toMultipleGroup.IsQuasiSplit)
    (hs : X.StableLocal) (hf : f ∈ A.D.stablyNull) : X.identitySum hq f = 0 := by
  unfold identitySum
  apply finsum_eq_zero_of_forall_eq_zero
  intro j
  apply mul_eq_zero_of_right
  apply finsum_eq_zero_of_forall_eq_zero
  intro δ
  exact mul_eq_zero_of_right _ (hs.1 j (.inr ⟨X.quasiSplit hq j⟩) δ f hf)

end GeometricLeviExpansion

theorem geometricLeviExpansion : GeometricLeviExpansionStatement.{u,v,w,r,s} := by
  refine ⟨compare_levi, ?_⟩
  intro F _ _ A L X T f h
  let := A.C.proper.reps.finite
  obtain ⟨g, hg, hm⟩ := h.2.2.2.2
  have hr (j : L.Index) := leviDatumRows.2 (X.inner j) _ (h.2.2.2.1 j)
  have htrace := ((geometricTrace T).2.2.2.2 f g hg).2 h.1 h.2.1
  obtain ⟨hs, he⟩ := compare_levi _ _ _ _ _ hm (fun j => (hr j).1)
  have hrows : (∑ᶠ j, X.ratio j * (X.rows f j).sum) = X.endoscopicSum f :=
    finsum_congr fun j => congrArg (X.ratio j * ·) (hr j).2.1
  rw [hrows] at he
  have hdiff := htrace.trans he
  have hi : T.endoscopicDifference f = X.endoscopicSum f := by
    by_cases hq : A.G.toMultipleGroup.IsQuasiSplit
    · exact X.invariant_eq T f h hq
    · simpa only [GeometricTrace.difference, dite_eq_right hq, ite_eq_right hq, sub_zero] using hdiff
  refine ⟨fun j => (hr j).2.2.1, hdiff, hi, ?_⟩
  intro hq
  rw [GeometricTrace.difference, dite_eq_left hq, ite_eq_left hq, hi] at hdiff
  have hc : T.residualDifference hq f = X.stableSum f := sub_right_inj.mp hdiff
  exact ⟨hs hq, hc, fun hl => ⟨hc.trans (X.identity_eq f hq hl),
    fun g hg' => X.identity_null g hq hl hg'⟩⟩

end Langlands.Stabilization.Geometric
