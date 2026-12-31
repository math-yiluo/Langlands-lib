import Langlands.Representation.Exponents.CasselmanChamberBoundCone

/-! # Testing the closed restricted-root cone on integral interior directions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ParabolicRootPresentation

open RealTorusSpace

variable {k : Type u} [Field k]
  {A : CommGroupScheme (Spec (CommRingCat.of k))}
  {G M P : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a)

/-- It suffices to test the lifts of all standard cocharacters. In particular,
when the complement is empty, this tests every direction and its negative. -/
theorem mem_nonnegCone_iff_standardPairing (hG : IsConnectedReductive G) (x : Vstar A) :
    x ∈ r.nonnegCone ↔ ∀ m : cocharacterLattice A,
      IsStandardCocharacter r.data.i r.data.ν r.data.J (cocharacterMapInt r.data.f m) →
      0 ≤ latticePair x m := by
  classical
  have hSfin : (simpleRelativeRoots r.data.i r.data.ν \ r.data.J).Finite :=
    r.finite_simpleRoots.sdiff
  let s := hSfin.toFinset
  have hs : ∀ {α}, α ∈ s ↔ α ∈ simpleRelativeRoots r.data.i r.data.ν ∧ α ∉ r.data.J :=
    fun {α} => by rw [hSfin.mem_toFinset]; rfl
  rw [nonnegCone, mem_restrictedRootNonnegCone_iff_roots r.data.i r.data.ν r.data.J
    r.data.f r.finite_simpleRoots s (by rw [hSfin.coe_toFinset])]
  constructor
  · rintro ⟨c, hc, rfl⟩ m hm
    rw [latticePair_apply, map_sum, LinearMap.sum_apply]
    apply Finset.sum_nonneg
    intro α hα
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← latticePair_apply,
      latticePair_restrictedRootVector, RelativeRoot.latticePairing_restrict_cocharacterMapInt]
    exact mul_nonneg (hc α hα) (by exact_mod_cast (hm.2.2 α (hs.mp hα).1 (hs.mp hα).2).le)
  intro h
  -- Shift by a fixed interior direction before taking arbitrarily large multiples.
  have hweak (m : cocharacterLattice A)
      (hm : ∀ α ∈ simpleRelativeRoots r.data.i r.data.ν, α ∉ r.data.J →
        0 ≤ latticePairing A (r.data.f ≫ α) m) : 0 ≤ latticePair x m := by
    obtain ⟨ζ, hζ⟩ := r.exists_standardCocharacter
    obtain ⟨b, hb⟩ := r.exists_standardCocharacter_lift hζ
    by_contra! hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (latticePair x b / -latticePair x m)
    have hn' := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hn
    have H : 0 ≤ latticePair x (n • m + b) := by
      apply h
      refine ⟨hζ.1, ?_, ?_⟩
      · intro α hα
        rw [← RelativeRoot.latticePairing_restrict_cocharacterMapInt,
          r.selectedRoot_restrict_eq_zero hα, map_zero, LinearMap.zero_apply]
      · intro α hα hJ
        rw [← RelativeRoot.latticePairing_restrict_cocharacterMapInt, map_add, map_nsmul]
        exact add_pos_of_nonneg_of_pos (nsmul_nonneg (hm α hα hJ) _) (by
          rw [RelativeRoot.latticePairing_restrict_cocharacterMapInt, hb]
          exact hζ.2.2 α hα hJ)
    rw [map_add, map_nsmul, nsmul_eq_mul] at H
    linarith
  obtain ⟨D, hD, ν, hν⟩ := r.exists_dual_cocharacters (r.linearIndependent_simpleRoots hG)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  let c : characterLattice r.data.T → ℝ := fun α => latticePair x (ν α) / D
  refine ⟨c, ?_, ?_⟩
  · intro α hα
    apply div_nonneg _ hDR.le
    apply hweak
    intro β hβ hβJ
    rw [hν α (hs.mp hα).1 (hs.mp hα).2 β hβ hβJ]
    split_ifs <;> omega
  apply sub_eq_zero.mp
  apply eq_zero_of_latticePair_eq_zero r.isCompatible.splitComponent.isCentralSplitTorus.1.1
  intro m
  let m' : cocharacterLattice A :=
    D • m - ∑ α ∈ s, latticePairing A (r.data.f ≫ α) m • ν α
  have hm' : ∀ β ∈ simpleRelativeRoots r.data.i r.data.ν, β ∉ r.data.J →
      latticePairing A (r.data.f ≫ β) m' = 0 := by
    intro β hβ hβJ
    simp only [m', map_sub, map_zsmul, map_sum, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun α hα => by
      rw [hν α (hs.mp hα).1 (hs.mp hα).2 β hβ hβJ])]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hs.mpr ⟨hβ, hβJ⟩, ite_true]
    ring
  have hzero : latticePair x m' = 0 := by
    have hneg := hweak (-m') (fun β hβ hJ => by rw [map_neg, hm' β hβ hJ, neg_zero])
    rw [map_neg, neg_nonneg] at hneg
    exact le_antisymm hneg (hweak m' fun β hβ hJ => (hm' β hβ hJ).ge)
  simp only [m', map_sub, map_zsmul, zsmul_eq_mul, map_sum, sub_eq_zero] at hzero
  rw [latticePair_apply, map_sub, LinearMap.sub_apply, sub_eq_zero, map_sum,
    LinearMap.sum_apply, ← latticePair_apply]
  apply mul_left_cancel₀ hDR.ne'
  rw [hzero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← latticePair_apply,
    latticePair_restrictedRootVector]
  unfold c
  field_simp

end Langlands.GroupScheme.ParabolicRootPresentation
