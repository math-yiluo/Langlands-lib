import Langlands.Endoscopy.Real.ProductRealLift
import Langlands.Representation.RealReductive.CompactCartanCorootEvaluation

/-! # The signed chamber and normalized coroot evaluations -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {k : s.I → ℕ}

/-- Evaluation at the coroot of a positive root in types C and D. -/
def corootValue (c : Index s → ℝ) (j : Index s) : RootAt j → ℝ
  | .inl _ => c j
  | .inr (i, true) => c j + c (i.castLE j.isLt.le)
  | .inr (i, false) => c j - c (i.castLE j.isLt.le)

namespace Chamber
variable (C : Chamber s k) (flip : Orthogonal s → Bool)

def signed (j : Index s) : ℝ :=
  if Function.extend C.place flip (fun _ => false) j then -(C.weight j : ℝ) else C.weight j

theorem abs_signed (j : Index s) : |C.signed flip j| = C.weight j := by
  unfold signed
  split <;> simp

theorem coroot_ne (j : Index s) (r : RootAt j) : corootValue (C.signed flip) j r ≠ 0 := by
  rcases r with a | ⟨i,b⟩
  · have hp : s.NO % 2 = 1 := by have := a.isLt; omega
    apply abs_pos.mp
    rw [corootValue, abs_signed]
    exact_mod_cast C.positive hp j
  · have h : |C.signed flip (i.castLE j.isLt.le)| < |C.signed flip j| := by
      rw [abs_signed, abs_signed]
      exact_mod_cast C.weight.strictMono (show i.castLE j.isLt.le < j from i.isLt)
    cases b
    · exact sub_ne_zero.mpr (fun he => h.ne' (congrArg abs he))
    · intro he
      have hh := eq_neg_of_add_eq_zero_left (show C.signed flip j +
        C.signed flip (i.castLE j.isLt.le) = 0 from he)
      rw [hh, abs_neg] at h
      exact lt_irrefl _ h

end Chamber

namespace Frame

variable (F : Frame R 𝔥 P s)

/-- The trace-dual coroot, normalized to give two on its root, has the
classical coordinate entries on the frame. -/
def StandardCoroots : Prop := ∀ (j : Index s) (r : RootAt j) (i : Index s),
  R.compactCartanCorootEvaluation (F.index ⟨j,r⟩).val (F.form i) =
    corootValue (fun l => if i = l then 1 else 0) j r

variable (C : Chamber s k) (flip : Orthogonal s → Bool)

theorem parameter_eq_sum : F.parameter k C.place flip =
    ∑ j, C.signed flip j • F.form j := by
  unfold parameter
  refine Fintype.sum_of_injective _ C.place.injective _ _ ?_ ?_
  · intro j hj
    simp [Chamber.signed, C.extra j hj]
  · intro i
    rw [Chamber.signed, C.place.injective.extend_apply, C.plane]
    split <;> simp only [neg_smul, Nat.cast_smul_eq_nsmul, smul_neg]

theorem parameter_coroot (hF : F.StandardCoroots) (j : Index s) (r : RootAt j) :
    R.compactCartanCorootEvaluation (F.index ⟨j,r⟩).val (F.parameter k C.place flip) =
      corootValue (C.signed flip) j r := by
  rw [F.parameter_eq_sum C flip, map_sum]
  simp only [map_smul, hF j r, smul_eq_mul]
  rcases r with _ | ⟨i,_|_⟩ <;>
    simp [corootValue, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem regular (ht : R.IsCompactCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hF : F.StandardCoroots) : R.IsRegularParameter 𝔥 (F.parameter k C.place flip) := by
  have hpos (α : 𝔥 →ₗ[ℝ] ℂ) (ha : α ∈ P) :
      R.rootPairing 𝔥 (F.parameter k C.place flip) α ≠ 0 := by
    obtain ⟨⟨j,r⟩,he⟩ := F.index.surjective ⟨α,ha⟩
    have h := F.parameter_coroot C flip hF j r
    rw [he, compactCartanCorootEvaluation_apply] at h
    intro hz
    exact C.coroot_ne flip j r (h.symm.trans (by simp [hz]))
  intro α hα
  rcases (hP.1 α).mp hα with h | h
  · exact hpos α h
  · simpa only [R.rootPairing_neg ht.2, neg_ne_zero] using hpos _ h

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
