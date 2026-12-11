import Langlands.Algebra.HarishChandra.BorelIndependence
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Reductivity from the split Cartan hypotheses

Root coordinates in an ambient ideal can be isolated by applying operators of the form
`ad h - α(h)`. Solvability then excludes every nonzero root coordinate from the radical.
-/

namespace Langlands.Algebra.HarishChandra

open LieAlgebra LieModule

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

namespace WeightBasis

variable (B : WeightBasis H)

/-- In a weight basis, bracketing by a Cartan element acts diagonally on coordinates. -/
theorem repr_lie (h : H) (x : L) (i : Fin B.n) :
    B.b.repr ⁅(h : L), x⁆ i = B.w i h * B.b.repr x i := by
  have hcoord : (B.b.coord i).comp (ad ℂ L (h : L)) = (B.w i h) • B.b.coord i := by
    apply B.b.ext
    intro j
    change B.b.coord i ⁅(h : L), B.b j⁆ = B.w i h • B.b.coord i (B.b j)
    rw [show ⁅(h : L), B.b j⁆ = B.w j h • B.b j from (mem_weightSpace _ _).mp (B.mem j) h,
      map_smul]
    by_cases hij : i = j
    · subst j
      rfl
    · simp [Module.Basis.coord_apply, Module.Basis.repr_self, hij]
  exact LinearMap.congr_fun hcoord x

private theorem eq_smul_basis_of_repr_eq_zero {x : L} {i : Fin B.n}
    (hx : ∀ j, j ≠ i → B.b.repr x j = 0) : x = B.b.repr x i • B.b i := by
  apply B.b.repr.injective
  apply Finsupp.ext
  intro j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hx j hj, Module.Basis.repr_self, Finsupp.single_eq_of_ne hj]

private theorem basis_mem_ideal_of_repr_ne_zero (I : LieIdeal ℂ L) {i : Fin B.n}
    (hi : ⇑(B.w i) ≠ 0) {x : L} (hx : x ∈ I) (hxi : B.b.repr x i ≠ 0) :
    B.b i ∈ I := by
  classical
  let p (n : ℕ) := ∃ y ∈ I, B.b.repr y i ≠ 0 ∧ (B.b.repr y).support.card = n
  have hp : ∃ n, p n := ⟨_, x, hx, hxi, rfl⟩
  obtain ⟨y, hy, hyi, hycard⟩ := Nat.find_spec hp
  have hy_zero (j : Fin B.n) (hj : j ≠ i) : B.b.repr y j = 0 := by
    by_contra hyj
    have hw : B.w i ≠ B.w j := fun heq => hj (B.line i j hi heq).symm
    obtain ⟨h, hh⟩ : ∃ h : H, B.w i h ≠ B.w j h := by
      by_contra! h
      exact hw (LinearMap.ext h)
    let z := ⁅(h : L), y⁆ - B.w j h • y
    have hz : z ∈ I := I.sub_mem (lie_mem_right ℂ L I (h : L) y hy) (I.smul_mem _ hy)
    have hcoord (k : Fin B.n) : B.b.repr z k = (B.w k h - B.w j h) * B.b.repr y k := by
      simp only [z, map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
        B.repr_lie, sub_mul]
    have hzi : B.b.repr z i ≠ 0 := by
      rw [hcoord]
      exact mul_ne_zero (sub_ne_zero.mpr hh) hyi
    have hsub : (B.b.repr z).support ⊆ (B.b.repr y).support := by
      intro k hk
      rw [Finsupp.mem_support_iff] at hk ⊢
      exact fun hzero => hk (by rw [hcoord, hzero, mul_zero])
    have hlt : (B.b.repr z).support ⊂ (B.b.repr y).support := by
      refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨j, Finsupp.mem_support_iff.mpr hyj, ?_⟩
      rw [Finsupp.notMem_support_iff, hcoord, sub_self, zero_mul]
    have hmin := Nat.find_min' hp (show p (B.b.repr z).support.card from ⟨z, hz, hzi, rfl⟩)
    exact (not_le_of_gt ((Finset.card_lt_card hlt).trans_eq hycard)) hmin
  have hy' : B.b.repr y i • B.b i ∈ I :=
    B.eq_smul_basis_of_repr_eq_zero hy_zero ▸ hy
  change B.b i ∈ I.toSubmodule
  simpa only [smul_smul, inv_mul_cancel₀ hyi, one_smul] using I.smul_mem (B.b.repr y i)⁻¹ hy'

private theorem mem_cartan_iff (hC : IsSplitCartan H) {x : L} :
    x ∈ H ↔ ∀ i, ⇑(B.w i) ≠ 0 → B.b.repr x i = 0 := by
  change x ∈ H.toSubmodule ↔ _
  rw [← hC.weightSpace_zero]
  change x ∈ weightSpace L (0 : H → ℂ) ↔ _
  constructor
  · intro hx i hi
    by_contra hxi
    exact hi (weight_eq_of_basis_repr_ne_zero B.b (fun i => ⇑(B.w i)) B.mem hx hxi)
  · intro hx
    rw [mem_weightSpace]
    intro h
    change ⁅(h : L), x⁆ = (0 : ℂ) • x
    rw [zero_smul]
    apply B.b.repr.injective
    apply Finsupp.ext
    intro i
    rw [map_zero, Finsupp.zero_apply, B.repr_lie]
    by_cases hi : ⇑(B.w i) = 0
    · rw [show B.w i h = 0 from congrFun hi h, zero_mul]
    · rw [hx i hi, mul_zero]

include B in
private theorem lie_eq_zero_of_lie_mem_cartan (hC : IsSplitCartan H) (h : H) {x : L}
    (hx : ⁅(h : L), x⁆ ∈ H) : ⁅(h : L), x⁆ = 0 := by
  apply B.b.repr.injective
  apply Finsupp.ext
  intro i
  rw [map_zero, Finsupp.zero_apply]
  by_cases hi : ⇑(B.w i) = 0
  · rw [B.repr_lie, show B.w i h = 0 from congrFun hi h, zero_mul]
  · exact (B.mem_cartan_iff hC).mp hx i hi

end WeightBasis

/-- A subalgebra satisfying `IsSplitCartan` is a Cartan subalgebra in the
nilpotent, self-normalizing sense. -/
theorem IsSplitCartan.isCartanSubalgebra [FiniteDimensional ℂ L] (hC : IsSplitCartan H) :
    H.IsCartanSubalgebra := by
  let _ : IsLieAbelian H := hC.isLieAbelian
  obtain ⟨B⟩ := hC.nonempty_weightBasis
  refine ⟨inferInstance, le_antisymm ?_ H.le_normalizer⟩
  intro x hx
  change x ∈ H.toSubmodule
  rw [← hC.weightSpace_zero]
  change x ∈ weightSpace L (0 : H → ℂ)
  rw [mem_weightSpace]
  intro h
  change ⁅(h : L), x⁆ = (0 : ℂ) • x
  rw [zero_smul]
  exact B.lie_eq_zero_of_lie_mem_cartan hC h ((H.mem_normalizer_iff' x).mp hx h h.2)

private theorem eq_zero_of_mem_solvable_of_sl2 (I : LieIdeal ℂ L) [IsSolvable I]
    {e f h : L} (he : e ∈ I) (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = (2 : ℂ) • e) :
    e = 0 := by
  obtain ⟨k, hk⟩ := IsSolvable.solvable (R := ℂ) (L := I)
  rw [I.derivedSeries_eq_bot_iff] at hk
  have hmem (n : ℕ) : e ∈ derivedSeriesOfIdeal ℂ L n I := by
    induction n with
    | zero => simpa only [derivedSeriesOfIdeal_zero] using he
    | succ n ih =>
      let D := derivedSeriesOfIdeal ℂ L n I
      have hh : h ∈ D := hef ▸ lie_mem_left ℂ L D e f ih
      have hbr : (2 : ℂ) • e ∈ ⁅D, D⁆ := hhe ▸ LieSubmodule.lie_mem_lie hh ih
      have h' := (⁅D, D⁆ : LieIdeal ℂ L).smul_mem (2 : ℂ)⁻¹ hbr
      rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h'
      rw [derivedSeriesOfIdeal_succ]
      exact h'
  simpa only [hk, LieSubmodule.mem_bot] using hmem k

/-- A finite-dimensional complex Lie algebra with a split Cartan subalgebra has central radical. -/
theorem IsSplitCartan.hasCentralRadical [FiniteDimensional ℂ L] (hC : IsSplitCartan H) :
    HasCentralRadical ℂ L := by
  obtain ⟨B⟩ := hC.nonempty_weightBasis
  let I := radical ℂ L
  have hI {x : L} (hx : x ∈ I) : x ∈ H := by
    apply (B.mem_cartan_iff hC).mpr
    intro i hi
    by_contra hxi
    have hbi := B.basis_mem_ideal_of_repr_ne_zero I hi hx hxi
    obtain ⟨e, he, f, _, h, hef, hroot⟩ :=
      hC.exists_sl2 (⇑(B.w i)) hi (B.weightSpace_ne_bot i)
    have heI : e ∈ I := by
      rw [B.eq_smul_basis_of_repr_eq_zero (x := e) (i := i) (fun j hj => by
        by_contra hej
        exact hj (B.line' i j hi
          (weight_eq_of_basis_repr_ne_zero B.b (fun i => ⇑(B.w i)) B.mem he hej).symm).symm)]
      exact I.smul_mem _ hbi
    have hhe : ⁅(h : L), e⁆ = (2 : ℂ) • e := by
      rw [← hroot]
      exact (mem_weightSpace _ _).mp he h
    have he0 := eq_zero_of_mem_solvable_of_sl2 I heI hef hhe
    rw [he0, zero_lie] at hef
    have hh : h = 0 := Subtype.ext hef.symm
    rw [hh, map_zero] at hroot
    exact two_ne_zero hroot.symm
  apply hasCentralRadical_of_radical_le
  intro x hx
  rw [center, mem_maxTrivSubmodule]
  intro y
  rw [← lie_skew, neg_eq_zero]
  exact B.lie_eq_zero_of_lie_mem_cartan hC ⟨x, hI hx⟩ (hI (lie_mem_left ℂ L I x y hx))

end Langlands.Algebra.HarishChandra
