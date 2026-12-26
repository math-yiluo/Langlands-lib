import Langlands.Endoscopy.Archimedean.PaleyWienerEstimateProof
import Langlands.Endoscopy.Archimedean.PaleyWienerSpace

/-! # The full and imaginary Paley–Wiener seminorms agree -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean.PW

namespace Data

variable {E : Type*} (P : Data E)

theorem full_iff_onAxis (r : Radius) (f : P.Family) : P.Full r f ↔ P.OnAxis r f := by
  constructor
  · intro h
    refine ⟨h.1, fun N e => ?_, fun N => ?_⟩
    · obtain ⟨C, hC, hle⟩ := h.2 N
      refine ⟨C, hC, fun w => le_trans ?_ (hle e w)⟩
      unfold weight
      gcongr
      simp
    · obtain ⟨C, hC, hle⟩ := h.2 N
      refine ⟨C, hC, fun e w hw => ?_⟩
      simpa [weight, hw] using hle e w
  · intro h
    refine ⟨h.1, fun N => ?_⟩
    obtain ⟨C, hC, hle⟩ := h.2.2 N
    exact ⟨C, hC, fun e => imaginaryAxisBound _ r r.property (P.size e) N (f e)
      (h.1 e) (h.2.1 N e) C (hle e)⟩

theorem seminorms_eq_axis (r : Radius) : P.seminorms r Set.univ = P.seminorms r P.axis := by
  funext N
  apply le_antisymm
  · intro f
    refine P.seminorm_le r Set.univ N f (apply_nonneg _ _) ?_
    rintro ⟨e, w⟩ -
    have h := (P.full_iff_onAxis r _).mp (P.readStage_full f)
    refine imaginaryAxisBound _ r r.property (P.size e) N (P.readStage r f e) (h.1 e)
      (h.2.1 N e) (P.seminorms r P.axis N f) ?_ w
    intro u hu
    have hpoint := P.point_le r P.axis N ⟨e,u⟩ hu f
    simpa [pointSeminorm_apply, weight, hu] using hpoint
  · intro f
    exact P.seminorm_le r P.axis N f (apply_nonneg _ _)
      (fun x _ => P.point_le r Set.univ N x (Set.mem_univ x) f)

end Data

/-- MW IV.1.3 comparison, with identical seminorms at every radius. -/
theorem paleyWienerComparison : PaleyWienerComparisonStatement := by
  intro E P
  refine ⟨P.full_iff_onAxis, P.seminorms_eq_axis, ?_⟩
  unfold Data.limitTopology
  congr 1
  apply Set.ext
  intro t
  simp only [Set.mem_ofPred_eq]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro r
  rw [P.seminorms_eq_axis r]

end Langlands.Endoscopy.Archimedean.PW
