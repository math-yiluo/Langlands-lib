import Langlands.Representation.RealReductive.CompactNumeratorWeights

/-! # Weight traces of the terms of a quadratic Casimir -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.FormalCharacter
open AddMonoidAlgebra Langlands.Algebra.HarishChandra Langlands.Algebra.LieCasimir LieModule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {W : Type*} [AddCommGroup W] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {I : Type*} [Fintype I] (b : Module.Basis I ℂ V) (w : I → W)

/-- The diagonal trace with a formal exponential attached to each basis vector. -/
def weightTrace : Module.End ℂ V →ₗ[ℂ] AddMonoidAlgebra ℂ W where
  toFun f := ∑ i, b.coord i (f (b i)) • single (w i) 1
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, mul_smul]

theorem weightTrace_diag (p : W → ℝ) (f : Module.End ℂ V)
    (hf : ∀ i, f (b i) = (p (w i) : ℂ) • b i) :
    weightTrace b w f = diag p (charSum w) := by
  classical
  change (∑ i, b.coord i (f (b i)) • single (w i) (1 : ℂ)) = _
  simp [hf, Module.Basis.coord_apply, charSum]

@[simp] theorem weightTrace_one : weightTrace b w 1 = charSum w := by
  classical
  change (∑ i, b.coord i ((1 : Module.End ℂ V) (b i)) • single (w i) (1 : ℂ)) = _
  simp [Module.Basis.coord_apply, charSum]

private theorem weightTrace_mul (f g : Module.End ℂ V) : weightTrace b w (f * g) =
    ∑ i, ∑ j, (b.coord j (g (b i)) * b.coord i (f (b j))) • single (w i) 1 := by
  change (∑ i, b.coord i (f (g (b i))) • single (w i) (1 : ℂ)) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← b.sum_repr (g (b i))]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_smul, Module.Basis.coord_apply]

/-- Moving a weight-raising operator around the trace introduces the inverse monomial. -/
theorem weightTrace_cycle (α : W) (f g : Module.End ℂ V)
    (hf : ∀ i j, w j ≠ w i + α → b.coord j (f (b i)) = 0) :
    weightTrace b w (g * f) = single (-α) 1 * weightTrace b w (f * g) := by
  rw [weightTrace_mul, weightTrace_mul, Finset.sum_comm]
  simp only [Finset.mul_sum, mul_smul_comm, single_mul_single, one_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w j = w i + α
  · rw [h, show -α + (w i + α) = w i by abel, mul_comm]
  · simp [hf i j h]

open private dualBasis_mem_neg_weightSpace mem_of_mem_zero_weightSpace from
  Langlands.Algebra.HarishChandra.HighestWeightCasimir

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} {X : H}
  (S : SortedWeightBasis H X) (B : LinearMap.BilinForm ℂ L) (hB : B.Nondegenerate)
  (hinv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hs : B.IsSymm)
  (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
local notation "D" => B.dualBasis hB S.b
local notation "Z" => (Finset.univ.filter fun i => realWeight S.w X i = 0)

include hB hinv in
theorem exists_opposite_index (i : Fin S.n) : ∃ j, S.w j = -S.w i := by
  have hn := (D).ne_zero i
  have hex : ∃ j, S.b.repr (D i) j ≠ 0 := by
    by_contra! h
    apply hn
    rw [← S.b.sum_repr (D i)]
    simp [h]
  obtain ⟨j, hj⟩ := hex
  exact ⟨j, weight_eq_of_basis_repr_ne_zero S.b S.w S.mem
    (dualBasis_mem_neg_weightSpace S B hB hinv i) hj⟩

variable (v : V) (Y : H) (hv : ∀ T : H, d (T : L) v = B (Y : L) (T : L) • v)
include hinv hs hv

theorem root_commutator_apply (i : Fin S.n) :
    d ⁅S.b i, D i⁆ v = S.w i Y • v := by
  have hm := dualBasis_mem_neg_weightSpace S B hB hinv i
  have hbr : ⁅S.b i, D i⁆ ∈ H := mem_of_mem_zero_weightSpace S
    (by simpa using bracket_mem_weightSpace_add (S.mem i) hm)
  refine (hv ⟨_, hbr⟩).trans ?_
  change B (Y : L) ⁅S.b i, D i⁆ • v = _
  rw [← hinv, S.lie_eq, map_smul, LinearMap.smul_apply, smul_eq_mul, hs.eq (S.b i) (D i)]
  simp [form_dual_left_eq_repr]

theorem cartan_sum_apply (hab : IsLieAbelian H) :
    (∑ i ∈ Z, d (S.b i) * d (D i)) v = B (Y : L) (Y : L) • v := by
  rw [← hv Y, ← S.b.sum_repr (Y : L), map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  simp only [Finset.sum_filter, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · have hm := dualBasis_mem_neg_weightSpace S B hB hinv i
    have hd : D i ∈ H := mem_of_mem_zero_weightSpace S (by simpa [(S.zero i h).2] using hm)
    have he : d (D i) v = B (Y : L) (D i) • v := hv ⟨_, hd⟩
    rw [Module.End.mul_apply, he, map_smul, hs.eq (Y : L) (D i), form_dual_left_eq_repr]
  · rw [S.repr_eq_zero_of_mem hab Y.property i (fun hw => h ((S.realWeight_eq_zero_iff i).mpr hw)),
      zero_smul]

omit hinv hs hv in
private theorem pair_diff [Module ℝ W] (P : LinearMap.BilinForm ℝ W)
    (χ f g : AddMonoidAlgebra ℂ W) (α : W)
    (hf : (1 - single (-α) 1) * f = diff P α χ)
    (hg : (1 - single (- -α) 1) * g = diff P (-α) χ) :
    (1 - single (-α) 1) * (f + g) = (1 + single (-α) 1) * diff P α χ := by
  have hn : diff P (-α) χ = -diff P α χ := by
    ext μ
    simp [diff]
  rw [hn, neg_neg] at hg
  have he : (single (-α) 1 : AddMonoidAlgebra ℂ W) * single α 1 = 1 := by
    rw [single_mul_single, neg_add_cancel, one_mul, one_def]
  rw [mul_add, hf, add_mul, one_mul]
  congr 1
  rw [← neg_neg (diff P α χ), ← hg, mul_neg, ← mul_assoc, mul_sub, he, mul_one,
    ← neg_mul, neg_sub]

omit hinv hs hv in
/-- Group the nonzero basis terms into pairs indexed by the positive labels. -/
theorem pair_root_terms [Module ℝ W] (P : LinearMap.BilinForm ℝ W)
    (χ : AddMonoidAlgebra ℂ W) (s : Finset W) (α : Fin S.n → W)
    (ho : ∀ i, ∃ j, α j = -α i)
    (hinj : ∀ i j, realWeight S.w X i ≠ 0 → α i = α j → i = j)
    (hneg : ∀ i j, α j = -α i → realWeight S.w X j = -realWeight S.w X i)
    (hp : ∀ i, 0 < realWeight S.w X i ↔ α i ∈ s) (hc : ∀ a ∈ s, ∃ i, α i = a)
    (J : Fin S.n → AddMonoidAlgebra ℂ W)
    (hj : ∀ i, realWeight S.w X i ≠ 0 → (1 - single (-α i) 1) * J i = diff P (α i) χ) :
    ∃ U : W → AddMonoidAlgebra ℂ W,
      (∀ a ∈ s, (1 - single (-a) 1) * U a = (1 + single (-a) 1) * diff P a χ) ∧
      (∑ i ∈ Z, J i) + ∑ a ∈ s, U a = ∑ i, J i := by
  classical
  let F (a : W) := if h : ∃ i, α i = a then J h.choose else 0
  let t := realWeight S.w X
  have he (i) (hi : t i ≠ 0) : F (α i) = J i := by
    have h : ∃ j, α j = α i := ⟨i, rfl⟩
    unfold F
    rw [dite_eq_left h, ← hinj i _ hi h.choose_spec.symm]
  refine ⟨fun a => F a + F (-a), ?_, ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := hc a ha
    obtain ⟨j, h⟩ := ho i
    have hpi := (hp i).mpr ha
    have hnj : t j < 0 := (hneg i j h).trans_lt (neg_neg_of_pos hpi)
    apply pair_diff
    · rw [he i hpi.ne', hj i hpi.ne']
    · rw [← h, he j hnj.ne, hj j hnj.ne]
  have hpos : (∑ i ∈ Finset.univ.filter (fun i => 0 < t i), J i) = ∑ a ∈ s, F a := by
    refine Finset.sum_bij (fun i _ => α i) ?_ ?_ ?_ ?_
    · exact fun i hi => (hp i).mp (Finset.mem_filter.mp hi).2
    · exact fun i hi j _ => hinj i j (Finset.mem_filter.mp hi).2.ne'
    · intro a ha
      obtain ⟨i, rfl⟩ := hc a ha
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp i).mpr ha⟩, rfl⟩
    · exact fun i hi => (he i (Finset.mem_filter.mp hi).2.ne').symm
  have hminus : (∑ i ∈ Finset.univ.filter (fun i => t i < 0), J i) = ∑ a ∈ s, F (-a) := by
    refine Finset.sum_bij (fun i _ => -α i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨j, h⟩ := ho i
      rw [← h, ← hp, hneg i j h]
      exact neg_pos.mpr (Finset.mem_filter.mp hi).2
    · exact fun i hi j _ h => hinj i j (Finset.mem_filter.mp hi).2.ne (neg_injective h)
    · intro a ha
      obtain ⟨i, rfl⟩ := hc a ha
      obtain ⟨j, h⟩ := ho i
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hneg i j h).trans_lt (neg_neg_of_pos ((hp i).mpr ha))⟩, by rw [h, neg_neg]⟩
    · intro i hi
      rw [neg_neg, he i (Finset.mem_filter.mp hi).2.ne]
  rw [Finset.sum_add_distrib, ← hpos, ← hminus]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (t i) 0 with h|h|h
  · simp [← show t i = realWeight S.w X i from rfl, h, h.ne, h.not_gt]
  · simp [← show t i = realWeight S.w X i from rfl, h]
  · simp [← show t i = realWeight S.w X i from rfl, h, h.ne', h.not_gt]

end Langlands.RealReductive.FormalCharacter
