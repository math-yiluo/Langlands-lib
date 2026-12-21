import Langlands.Endoscopy.Real.ProductRealChamberSeed
import Langlands.Endoscopy.Real.ProductRealOrbit

/-! # Signed plane placements on a compact Cartan -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup CM
open scoped RealReductive

universe u v w
variable {s : Shape} {k : s.I → ℕ}

namespace Chamber
variable (C : Chamber s k) (m : Move s)

/-- Position of each plane after a signed permutation of the ordered coordinates. -/
def position : Position s := C.place.trans m.1.toEmbedding

/-- Inversions of the plane characters, indexed before permutation. -/
def signs : Orthogonal s → Bool := m.2 ∘ C.place

theorem exists_move (p : Position s) (b : Orthogonal s → Bool) :
    ∃ m : Move s, C.position m = p ∧ C.signs m = b := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair C.place p C.place.injective p.injective
  refine ⟨(σ,Function.extend C.place b (fun _ => false)), ?_, ?_⟩
  · exact Function.Embedding.ext hσ
  · exact funext fun i => C.place.injective.extend_apply b (fun _ => false) i

theorem abs_exponent (j : Index s) : |(C.exponent m j : ℝ)| = C.weight (m.1.symm j) := by
  unfold exponent
  dsimp only
  split <;> simp

theorem moved_coroot_ne (j : Index s) (r : RootAt j) :
    corootValue (fun i => (C.exponent m i : ℝ)) j r ≠ 0 := by
  rcases r with a | ⟨i,b⟩
  · have hp : s.NO % 2 = 1 := by have := a.isLt; omega
    apply abs_pos.mp
    rw [corootValue, abs_exponent]
    exact_mod_cast C.positive hp _
  · let l := i.castLE j.isLt.le
    have h : |(C.exponent m j : ℝ)| ≠ |(C.exponent m l : ℝ)| := by
      rw [abs_exponent, abs_exponent]
      exact_mod_cast C.weight.injective.ne (m.1.symm.injective.ne (show l < j from i.isLt).ne')
    cases b
    · exact sub_ne_zero.mpr fun he => h (congrArg abs he)
    · intro he
      have hh := eq_neg_of_add_eq_zero_left (show (C.exponent m j : ℝ) +
        (C.exponent m l : ℝ) = 0 from he)
      exact h ((congrArg abs hh).trans (abs_neg _))

end Chamber

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)}

namespace Frame
variable (F : Frame R 𝔥 P s) (C : Chamber s k) (m : Move s)

theorem parameter_move : F.parameter k (C.position m) (C.signs m) =
    ∑ j, (C.exponent m j : ℝ) • F.form j := by
  rw [← Equiv.sum_comp m.1]
  unfold parameter
  refine Fintype.sum_of_injective _ C.place.injective _ _ ?_ ?_
  · intro j hj
    simp [Chamber.exponent, C.extra j hj]
  · intro i
    simp only [Chamber.exponent, Equiv.symm_apply_apply, C.plane, Chamber.position,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Chamber.signs, Function.comp_apply]
    split <;> simp only [Int.cast_neg, Int.cast_natCast, neg_smul, Nat.cast_smul_eq_nsmul, smul_neg]

theorem moved_coroot (hF : F.StandardCoroots) (j : Index s) (r : RootAt j) :
    R.compactCartanCorootEvaluation (F.index ⟨j,r⟩).val
      (F.parameter k (C.position m) (C.signs m)) =
      corootValue (fun i => (C.exponent m i : ℝ)) j r := by
  rw [F.parameter_move C m, map_sum]
  simp only [map_smul, hF j r, smul_eq_mul]
  rcases r with _ | ⟨i,_|_⟩ <;>
    simp [corootValue, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

variable (ht : R.IsCompactCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P)
  (hF : F.StandardCoroots) (p : Position s) (b : Orthogonal s → Bool)

include C ht hP hF in
theorem regular_position : R.IsRegularParameter 𝔥 (F.parameter k p b) := by
  obtain ⟨m,rfl,rfl⟩ := C.exists_move p b
  have hpos (α : 𝔥 →ₗ[ℝ] ℂ) (ha : α ∈ P) :
      R.rootPairing 𝔥 (F.parameter k (C.position m) (C.signs m)) α ≠ 0 := by
    obtain ⟨⟨j,r⟩,he⟩ := F.index.surjective ⟨α,ha⟩
    have h := F.moved_coroot C m hF j r
    rw [he, compactCartanCorootEvaluation_apply] at h
    intro hz
    exact C.moved_coroot_ne m j r (h.symm.trans (by simp [hz]))
  intro α hα
  rcases (hP.1 α).mp hα with h | h
  · exact hpos α h
  · simpa only [R.rootPairing_neg ht.2, neg_ne_zero] using hpos _ h

variable (hc : R.IsConnectedRealPoints)

include C ht hP hF hc in
theorem realize_position (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ π : HilbertRepresentation.{v,w} G,
      DiscreteOccurrence R 𝔥 P (F.lift k p b) μ 1 π := by
  have hr := F.regular_position C ht hP hF p b
  have hd := F.differential k p b ht.isThetaStableCartan hP
  exact (F.seed k p b ht.isThetaStableCartan hP hr (noNegative hc ht hP hd hr)).realize
    hc ht.isEllipticCartan hP μ

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
