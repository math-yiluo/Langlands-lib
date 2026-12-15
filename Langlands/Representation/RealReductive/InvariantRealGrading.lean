import Langlands.Representation.RealReductive.GradedAdjointCentralizer
import Langlands.Representation.RealReductive.CompactCartanTensorComplements
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # Real gradings invariant under a normalizing automorphism -/

noncomputable section
set_option autoImplicit false

open Module

namespace Langlands.RealReductive

open private RealReductiveGroup.isSemisimple_of_eigenbasis from
  Langlands.Representation.RealReductive.CompactCartanTensorComplements

namespace RealGrading

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Sum of the spaces with real nonnegative weights. -/
def nonnegativePart (A : End ℂ V) : Submodule ℂ V :=
  ⨆ c : {c : ℝ // 0 ≤ c}, A.eigenspace (c.val : ℂ)

theorem exists_weight_of_mem_iSup {J : Type*} {A : End ℂ V} {c : J → ℂ}
    {x : V} {a : ℂ} (hx : x ≠ 0) (ha : A x = a • x)
    (h : x ∈ ⨆ j, A.eigenspace (c j)) : ∃ j, c j = a := by
  by_contra! he
  have hle : (⨆ j, A.eigenspace (c j)) ≤ ⨆ (b : ℂ) (_ : b ≠ a), A.eigenspace b :=
    iSup_le fun j => le_iSup₂_of_le (c j) (he j) le_rfl
  exact hx (Submodule.disjoint_def.mp (Module.End.eigenspaces_iSupIndep A a) x
    (Module.End.mem_eigenspace_iff.mpr ha) (hle h))

theorem mem_nonnegativePart_iff {A : End ℂ V} {x : V} {a : ℝ}
    (hx : x ≠ 0) (ha : A x = (a : ℂ) • x) : x ∈ nonnegativePart A ↔ 0 ≤ a := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_weight_of_mem_iSup hx ha
      (c := fun t : {c : ℝ // 0 ≤ c} => (t.val : ℂ)) h
    exact (Complex.ofReal_injective hc) ▸ c.property
  · intro h
    exact Submodule.mem_iSup_of_mem (⟨a, h⟩ : {c : ℝ // 0 ≤ c})
      (Module.End.mem_eigenspace_iff.mpr ha)

variable [FiniteDimensional ℂ V]

private theorem basis_in_span {s : Set V} (h : Submodule.span ℂ s = ⊤) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ i, b i ∈ s := by
  classical
  obtain ⟨t, ht, hts, hindep⟩ := exists_linearIndependent ℂ s
  let b : Basis t ℂ V := Basis.mk hindep (by rw [Subtype.range_coe, hts, h])
  let e := b.indexEquiv (finBasis ℂ V)
  refine ⟨b.reindex e, fun i => ?_⟩
  rw [Basis.reindex_apply, Basis.mk_apply]
  exact ht (e.symm i).property

private theorem semisimple_of_real_span (A : End ℂ V)
    (h : (⨆ c : ℝ, A.eigenspace (c : ℂ)) = ⊤) : A.IsSemisimple := by
  let s : Set V := ⋃ c : ℝ, ↑(A.eigenspace (c : ℂ))
  obtain ⟨b, hb⟩ := basis_in_span (s := s) (by simpa only [s, Submodule.span_iUnion,
    Submodule.span_eq] using h)
  choose c hc using fun i => Set.mem_iUnion.mp (hb i)
  exact RealReductiveGroup.isSemisimple_of_eigenbasis A b (fun i => (c i : ℂ))
    fun i => Module.End.mem_eigenspace_iff.mp (hc i)

/-- A simultaneous real weight basis for a commuting family with spanning real eigenspaces. -/
theorem simultaneous_basis {J : Type*} (f : J → End ℂ V)
    (hc : Pairwise fun i j => Commute (f i) (f j))
    (h : ∀ j, (⨆ c : ℝ, (f j).eigenspace (c : ℂ)) = ⊤) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (w : J → Fin (finrank ℂ V) → ℝ),
      ∀ j i, f j (b i) = (w j i : ℂ) • b i := by
  classical
  have hs (j : J) := semisimple_of_real_span (f j) (h j)
  have hmax (j : J) : ⨆ μ : ℂ, (f j).maxGenEigenspace μ = ⊤ := by
    simp_rw [(hs j).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
    exact (hs j).iSup_eigenspace_eq_top
  have hspan := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    f hc hmax
  simp_rw [(hs _).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hspan
  let s : Set V := ⋃ χ : J → ℂ, ↑(⨅ j, (f j).eigenspace (χ j))
  obtain ⟨b, hb⟩ := basis_in_span (s := s) (by simpa only [s, Submodule.span_iUnion,
    Submodule.span_eq] using hspan)
  have hex (j : J) (i : Fin (finrank ℂ V)) : ∃ a : ℝ, f j (b i) = (a : ℂ) • b i := by
    obtain ⟨χ, hχ⟩ := Set.mem_iUnion.mp (hb i)
    have he := Module.End.mem_eigenspace_iff.mp ((iInf_le (fun k => (f k).eigenspace (χ k)) j) hχ)
    obtain ⟨a, ha⟩ := exists_weight_of_mem_iSup (b.ne_zero i) he (c := Complex.ofReal)
      (by rw [h j]; exact Submodule.mem_top)
    exact ⟨a, by rw [ha, he]⟩
  choose w hw using hex
  exact ⟨b, w, hw⟩

omit [FiniteDimensional ℂ V] in
private theorem span_of_intertwining (A B : End ℂ V) (e : V ≃ₗ[ℂ] V)
    (he : ∀ x, e (A x) = B (e x)) (h : (⨆ c : ℝ, A.eigenspace (c : ℂ)) = ⊤) :
    (⨆ c : ℝ, B.eigenspace (c : ℂ)) = ⊤ := by
  have hle (c : ℝ) : (A.eigenspace (c : ℂ)).map e.toLinearMap ≤ B.eigenspace (c : ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change B (e x) = _
    rw [← he, Module.End.mem_eigenspace_iff.mp hx, map_smul]
    rfl
  have hle' := iSup_mono hle
  rw [← Submodule.map_iSup, h, Submodule.map_top, LinearEquiv.range] at hle'
  exact top_unique hle'

omit [FiniteDimensional ℂ V] in
private theorem eigen_of_intertwining {A B : End ℂ V} (e : V ≃ₗ[ℂ] V)
    (he : ∀ x, e (A x) = B (e x)) {x : V} {c : ℂ} (hx : B x = c • x) :
    A (e.symm x) = c • e.symm x := by
  apply e.injective
  rw [he, map_smul, e.apply_symm_apply, hx]

variable {ι : Type*} [Fintype ι] {b : Basis ι ℂ V} {w : ℕ → ι → ℝ}
  {f : ℕ → End ℂ V} {e : ℕ → V ≃ₗ[ℂ] V}

private theorem exists_repeat (hb : ∀ n i, f n (b i) = (w n i : ℂ) • b i)
    (he : ∀ n x, e n (f 0 x) = f n (e n x)) : ∃ n m : ℕ, n < m ∧ f n = f m := by
  classical
  let S := spectrum ℂ (f 0)
  have : Finite S := (Module.End.finite_spectrum (f 0)).to_subtype
  have hs (n : ℕ) (i : ι) : (w n i : ℂ) ∈ S := by
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mp
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := (e n).symm (b i))
    exact ⟨Module.End.mem_eigenspace_iff.mpr (eigen_of_intertwining (e n) (he n) (hb n i)),
      (map_ne_zero_iff _ (e n).symm.injective).mpr (b.ne_zero i)⟩
  let a (n : ℕ) (i : ι) : S := ⟨w n i, hs n i⟩
  obtain ⟨n, m, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite a
  have hnm : f n = f m := by
    apply b.ext
    intro i
    rw [hb, hb, show (w n i : ℂ) = w m i from congrArg Subtype.val (congrFun heq i)]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨n, m, h, hnm⟩
  · exact ⟨m, n, h, hnm.symm⟩

omit [FiniteDimensional ℂ V] in
private theorem weight_coordinate {A : End ℂ V} {w : ι → ℝ}
    (hA : ∀ i, A (b i) = (w i : ℂ) • b i) (x : V) (i : ι) :
    b.repr (A x) i = (w i : ℂ) * b.repr x i := by
  classical
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, hA, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), mul_comm]

omit [FiniteDimensional ℂ V] in
private theorem ker_le_of_sum_weights (hb : ∀ n i, f n (b i) = (w n i : ℂ) • b i)
    (hpos : ∀ n i, 0 ≤ w n i ↔ 0 ≤ w 0 i) {p : ℕ} (hp : 0 < p)
    {B : End ℂ V} (hB : ∀ i, B (b i) = ((∑ n ∈ Finset.range p, w n i : ℝ) : ℂ) • b i) :
    LinearMap.ker B ≤ LinearMap.ker (f 0) := by
  intro x hx
  have hz := LinearMap.mem_ker.mp hx
  apply LinearMap.mem_ker.mpr
  apply b.repr.injective
  ext i
  rw [weight_coordinate (b := b) (A := f 0) (w := w 0) (hb 0) x i, map_zero, Finsupp.zero_apply]
  have h := weight_coordinate (b := b) (A := B) (w := fun i => ∑ n ∈ Finset.range p, w n i) hB x i
  rw [hz, map_zero, Finsupp.zero_apply] at h
  rcases mul_eq_zero.mp h.symm with h | h
  · have hsum := Complex.ofReal_eq_zero.mp h
    have hzero : w 0 i = 0 := by
      by_cases ha : 0 ≤ w 0 i
      · exact (Finset.sum_eq_zero_iff_of_nonneg (fun n _ => (hpos n i).mpr ha)).mp
          hsum 0 (Finset.mem_range.mpr hp)
      · have hlt : ∀ n, w n i < 0 := fun n => lt_of_not_ge (mt (hpos n i).mp ha)
        exact False.elim ((Finset.sum_neg (fun n _ => hlt n) ⟨0, Finset.mem_range.mpr hp⟩).ne hsum)
    rw [hzero, Complex.ofReal_zero, zero_mul]
  · rw [h, mul_zero]

section Lie

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  (T : L) (g : L ≃ₗ⁅ℂ⁆ L)

local notation "D" => LieAlgebra.ad ℂ L

/-- If the powers of an automorphism give commuting conjugates of a real grading
and preserve its nonnegative part, a sum of conjugates has invariant adjoint
operator and introduces no new vectors of degree zero. -/
theorem exists_invariant (hspan : (⨆ c : ℝ, ((D) T).eigenspace (c : ℂ)) = ⊤)
    (hcomm : ∀ n m : ℕ, ⁅(g ^ n) T, (g ^ m) T⁆ = 0)
    (hg : ∀ x, g x ∈ nonnegativePart ((D) T) ↔ x ∈ nonnegativePart ((D) T)) :
    ∃ (S : L) (b : Basis (Fin (finrank ℂ L)) ℂ L) (a : Fin (finrank ℂ L) → ℝ),
      (∀ i, ⁅S, b i⁆ = (a i : ℂ) • b i) ∧
      (∀ x : L, g ⁅S, x⁆ = ⁅S, g x⁆) ∧ ∀ x : L, ⁅S, x⁆ = 0 → ⁅T, x⁆ = 0 := by
  let f (n : ℕ) := (D) ((g ^ n) T)
  let e (n : ℕ) := (g ^ n).toLinearEquiv
  have he (n : ℕ) (x : L) : e n (f 0 x) = f n (e n x) := by
    simp only [f, e, pow_zero, LieAlgebra.ad_apply, one_apply_eq_self, LieEquiv.coe_toLinearEquiv,
      LieEquiv.map_lie]
  have h0 : f 0 = (D) T := by simp [f]
  have hc : Pairwise fun n m => Commute (f n) (f m) := by
    intro n m _
    apply LinearMap.ext
    intro x
    simp only [Module.End.mul_apply, f, LieAlgebra.ad_apply]
    rw [leibniz_lie, hcomm, zero_lie, zero_add]
  obtain ⟨b, w, hb⟩ := simultaneous_basis f hc (fun n => span_of_intertwining (f 0) (f n)
    (e n) (he n) (by rw [h0]; exact hspan))
  have hn (n : ℕ) (x : L) : e n x ∈ nonnegativePart (f 0) ↔ x ∈ nonnegativePart (f 0) := by
    rw [h0]
    induction n with
    | zero => simp [e]
    | succ n ih =>
      change (g ^ (n + 1)) x ∈ _ ↔ _
      rw [pow_succ', lieEquiv_mul_apply, hg]
      exact ih
  have hpos (n : ℕ) (i : Fin (finrank ℂ L)) : 0 ≤ w n i ↔ 0 ≤ w 0 i := by
    have hne := (map_ne_zero_iff _ (e n).symm.injective).mpr (b.ne_zero i)
    rw [← mem_nonnegativePart_iff hne (eigen_of_intertwining (e n) (he n) (hb n i)),
      ← mem_nonnegativePart_iff (b.ne_zero i) (hb 0 i), ← hn n ((e n).symm (b i)),
      LinearEquiv.apply_symm_apply]
  obtain ⟨n, m, hlt, hrep⟩ := exists_repeat hb he
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
  have hp : 0 < p := by omega
  have hper : f 0 = f p := by
    apply LinearMap.ext
    intro x
    apply (e n).injective
    rw [he, hrep]
    change ⁅(g ^ (n + p)) T, (g ^ n) x⁆ = (g ^ n) ⁅(g ^ p) T, x⁆
    rw [pow_add, lieEquiv_mul_apply, LieEquiv.map_lie]
  let S := ∑ n ∈ Finset.range p, (g ^ n) T
  let a (i : Fin (finrank ℂ L)) := ∑ n ∈ Finset.range p, w n i
  have hS (x : L) : ⁅S, x⁆ = ∑ n ∈ Finset.range p, f n x := by
    change (D) S x = _
    simp only [S, map_sum, LinearMap.sum_apply, f]
  have hB (i) : ⁅S, b i⁆ = (a i : ℂ) • b i := by
    rw [hS]
    simp only [hb, a, Complex.ofReal_sum, Finset.sum_smul]
  refine ⟨S, b, a, hB, fun x => ?_, fun x hx => ?_⟩
  · have hshift (n : ℕ) : g (f n x) = f (n + 1) (g x) := by
      change g ⁅(g ^ n) T, x⁆ = ⁅(g ^ (n + 1)) T, g x⁆
      rw [pow_succ', lieEquiv_mul_apply, LieEquiv.map_lie]
    rw [hS, map_sum, hS]
    simp only [hshift]
    have ht := Finset.sum_range_succ' (fun n => f n (g x)) p
    rw [Finset.sum_range_succ, hper] at ht
    exact (add_right_cancel ht).symm
  · have hx' := ker_le_of_sum_weights hb hpos hp (B := (D) S) hB
      (show x ∈ LinearMap.ker ((D) S) from hx)
    rw [h0] at hx'
    exact hx'

end Lie
end RealGrading
end Langlands.RealReductive
