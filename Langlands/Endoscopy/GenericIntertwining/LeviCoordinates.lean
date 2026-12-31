import Langlands.Endoscopy.GenericIntertwining.AdjacentFrame

/-! # The coordinate of a separating Levi -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
open ClassicalTits ClassicalWeight

variable {ι : Type*} [Fintype ι]

/-- Projection to the parameter of a line along the kernel of an integral form. -/
def wallProjection (a : ι → ℤ) (d : ι → ℂ) : (ι → ℂ) →L[ℂ] ℂ :=
  (∑ i, d i * (a i : ℂ))⁻¹ • ∑ i, (a i : ℂ) • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)

namespace wallProjection
variable {a b : ι → ℤ} {d : ι → ℂ}

theorem apply (a : ι → ℤ) (d s : ι → ℂ) :
    wallProjection a d s = (∑ i, s i * (a i : ℂ)) / (∑ i, d i * (a i : ℂ)) := by
  simp only [wallProjection, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem line (a : ι → ℤ) (d : ι → ℂ) (z : ℂ) :
    (∑ i, d i * z * (a i : ℂ)) = z * ∑ i, d i * (a i : ℂ) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem section_eq (h : ∑ i, d i * (a i : ℂ) ≠ 0) (z : ℂ) :
    wallProjection a d (fun i => d i * z) = z := by
  rw [apply, line, mul_div_cancel_right₀ _ h]

/-- Vanishing of the two-by-two minors suffices. Neither a primitive
integral form nor a nonzero coefficient of the second form is needed. -/
theorem preserves (h : ∑ i, d i * (a i : ℂ) ≠ 0)
    (he : ∀ i j, a i * b j = a j * b i) (s : ι → ℂ) :
    (∑ i, d i * wallProjection a d s * (b i : ℂ)) = ∑ i, s i * (b i : ℂ) := by
  rw [line, apply, div_mul_eq_mul_div, div_eq_iff h, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hab : (a i : ℂ) * b j = (a j : ℂ) * b i := by exact_mod_cast he i j
  linear_combination s i * d j * hab

end wallProjection

variable {kind : Kind} {n : ℕ} {k : Type*} [Field k] {G : Type*} [Group G]
    {U : Frame kind n k G} {L : Levi kind n} {T : Subgroup G}
    {α β : Weight n} {wt : ι → Lattice n}

/-- The hyperplane of a positive restricted coroot consists of
cocharacters central in the larger Levi. -/
def CentralCoordinate (U : Frame kind n k G) (L : Levi kind n) (T : Subgroup G)
    (α : Weight n) : Prop :=
  α ∈ positiveWeights L ∧ ∀ x ∈ L.splitCenter, α x = 0 → CentralIn U T x

namespace CentralCoordinate

omit [Fintype ι] in
theorem combination (hc : CentralCoordinate U L T α) (hw : ∀ i, wt i ∈ L.splitCenter)
    (i j : ι) : CentralIn U T (α (wt i) • wt j - α (wt j) • wt i) := by
  have hm := L.splitCenter.sub_mem (L.splitCenter.zsmul_mem (hw j) (α (wt i)))
    (L.splitCenter.zsmul_mem (hw i) (α (wt j)))
  apply hc.2 _ hm
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hc.1).2
  rw [restrict_eval r _ hm, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, restrict_eval r _ (hw i), restrict_eval r _ (hw j), mul_comm,
    sub_self]

omit [Fintype ι] in
theorem minors (hc : CentralCoordinate U L T α) (hw : ∀ i, wt i ∈ L.splitCenter)
    {B : Subgroup G} (hb : β ∈ leviWeights U L T B) (i j : ι) :
    α (wt i) * β (wt j) = α (wt j) * β (wt i) := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
  have h := (Finset.mem_filter.mp hr).2.2 _ (L.splitCenter.sub_mem
    (L.splitCenter.zsmul_mem (hw j) (α (wt i))) (L.splitCenter.zsmul_mem (hw i) (α (wt j))))
    (hc.combination hw i j)
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  rw [restrict_eval r _ (hw i), restrict_eval r _ (hw j)]
  exact sub_eq_zero.mp h

theorem preserves [TopologicalSpace G] {η : Type*} {std : η → Parabolic G} {M : Subgroup G}
    {Q R : LeviParabolic M} (hc : CentralCoordinate U L T α) (hw : ∀ i, wt i ∈ L.splitCenter)
    (hp : WeightPartition std M U L) (hQ : Q ∈ parabolicsWithLevi std M)
    (hR : R ∈ parabolicsWithLevi std M) (hT : separatingLevis std M Q R = {T})
    (hb : β ∈ nilradicalWeights U L Q.P \ nilradicalWeights U L R.P)
    {d : ι → ℂ} (hd : blockExponent wt α d ≠ 0) (s : ι → ℂ) :
    blockExponent wt β (fun i => d i * wallProjection (α ∘ wt) d s) = blockExponent wt β s := by
  have hf : (separatingLevis std M Q R).Finite := hT.symm ▸ Set.finite_singleton T
  obtain ⟨T', hT', hb'⟩ := (hp.mem_iff hQ hR hf β).mp hb
  rw [hT, Set.mem_singleton_iff] at hT'
  subst T'
  exact wallProjection.preserves (a := α ∘ wt) (b := β ∘ wt) (d := d) hd (hc.minors hw hb') s

end CentralCoordinate
end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
