import Langlands.BaseChange.Unitary.PrincipalSeriesRootIdentification
import Langlands.BaseChange.Unitary.PrincipalSeriesIntertwiningFactorization

/-! # Transport of spherical factors along a Weyl product

See `PrincipalSeriesRootTransport.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RootData

variable {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  {T : TorusCoordinates B} (R : RootData T)

/-- The Weyl element takes the positive root at `i` to the positive root at `j`. -/
def MapsRoot (x : B.W) (i j : Fin R.count) : Prop :=
  ∀ τ, R.root i (R.action x⁻¹ (Multiplicative.ofAdd τ)).toAdd = R.root j τ

variable {R} {x s : B.W} {i j : Fin R.count} {t : T.Lattice}

theorem MapsRoot.symm (h : R.MapsRoot x i j) : R.MapsRoot x⁻¹ j i := by
  intro τ
  rw [inv_inv, ← h, ofAdd_toAdd, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel,
    map_one, MulAut.one_apply, toAdd_ofAdd]

/-- Conjugate the reflection formula and use uniqueness of the coroot. -/
theorem MapsRoot.coroot [Finite B.W] (h : R.MapsRoot x i j) :
    (R.action x⁻¹ (Multiplicative.ofAdd (R.coroot j))).toAdd = R.coroot i := by
  symm
  apply R.coroot_unique i (x⁻¹ * R.reflection j * x)
  · rw [h, R.coroot_pairing]
  intro τ
  have hr := congrArg Multiplicative.ofAdd
    (R.reflection_action j (R.action x (Multiplicative.ofAdd τ)).toAdd)
  have he := h.symm τ
  rw [inv_inv] at he
  rw [ofAdd_toAdd, ofAdd_toAdd, he, ofAdd_sub, ofAdd_toAdd, ofAdd_zsmul] at hr
  rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, hr, map_div, map_zpow,
    ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply,
    toAdd_div, toAdd_ofAdd, toAdd_zpow]

theorem MapsRoot.z_translate [Finite B.W] (h : R.MapsRoot x i j)
    (n : B.WeylRepresentative) (hn : n.classOf = x) (χ : B.UnramifiedCharacter) :
    R.z (n.translate χ) j = R.z χ i := by
  apply congrArg Units.val
  apply T.toMonoidHom_eq_of_valuation_eq χ
  rw [MulEquiv.coe_toMonoidHom, R.valuation_equivariant, hn, TorusCoordinates.atUniformizer,
    TorusCoordinates.atUniformizer, T.valuation_uniformizer, T.valuation_uniformizer,
    ← h.coroot, ofAdd_toAdd]

theorem IsRegularPositive.mem_inversions_iff (ht : R.IsRegularPositive t) (x : B.W)
    (k : Fin R.count) : k ∈ R.inversions x ↔
    R.root k (R.action x⁻¹ (Multiplicative.ofAdd t)).toAdd < 0 := by
  classical
  simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, hl⟩
    rw [hl]
    exact neg_neg_of_pos (ht l)
  · intro hn
    obtain ⟨l, hl | hl⟩ := R.root_action x⁻¹ k
    · rw [hl] at hn
      exact False.elim ((ht l).not_gt hn)
    · exact ⟨l, hl⟩

theorem IsRegularPositive.root_pos_iff (ht : R.IsRegularPositive t) (x : B.W)
    (k : Fin R.count) : 0 < R.root k (R.action x⁻¹ (Multiplicative.ofAdd t)).toAdd ↔
      k ∉ R.inversions x := by
  rw [ht.mem_inversions_iff]
  obtain ⟨l, hl | hl⟩ := R.root_action x⁻¹ k <;> rw [hl] <;> have := ht l <;> omega

theorem MapsRoot.notMem_inversions (h : R.MapsRoot x i j) (ht : R.IsRegularPositive t) :
    i ∉ R.inversions x := by
  rw [← ht.root_pos_iff, h]
  exact ht j

theorem IsRegularPositive.inversions_one (ht : R.IsRegularPositive t) :
    R.inversions 1 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k
  rw [← ht.root_pos_iff, inv_one, map_one, MulAut.one_apply, toAdd_ofAdd]
  exact ht k

theorem MapsRoot.inversions_mul (h : R.MapsRoot x i j) (ht : R.IsRegularPositive t)
    (hs : R.inversions s = {j}) : R.inversions (s * x) = insert i (R.inversions x) := by
  ext k
  rw [Finset.mem_insert, ht.mem_inversions_iff, mul_inv_rev, map_mul, MulAut.mul_apply]
  obtain ⟨l, hl | hl⟩ := R.root_action x⁻¹ k
  · have hk : R.MapsRoot x k l := hl
    have he : l = j ↔ k = i := by
      constructor
      · intro e
        apply R.root_injective
        subst_vars
        apply AddMonoidHom.ext
        intro τ
        exact (hk.symm τ).symm.trans (h.symm τ)
      · intro e
        apply R.root_injective
        subst_vars
        apply AddMonoidHom.ext
        intro τ
        exact (hl τ).symm.trans (h τ)
    specialize hl (R.action s⁻¹ (Multiplicative.ofAdd t)).toAdd
    rw [ofAdd_toAdd] at hl
    rw [hl, ← ht.mem_inversions_iff, hs, Finset.mem_singleton, he,
      or_iff_left (hk.notMem_inversions ht)]
  · have hlne : l ≠ j := by
      intro e
      have he := hl (R.action x (Multiplicative.ofAdd t)).toAdd
      rw [ofAdd_toAdd, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        MulAut.one_apply, toAdd_ofAdd, e] at he
      have hj := h.symm t
      rw [inv_inv] at hj
      rw [hj] at he
      exact (ht k).not_gt (he ▸ neg_neg_of_pos (ht i))
    have hp := (ht.root_pos_iff s l).mpr (by simpa only [hs, Finset.mem_singleton] using hlne)
    have hk : k ∈ R.inversions x := by
      rw [ht.mem_inversions_iff, hl]
      exact neg_neg_of_pos (ht l)
    specialize hl (R.action s⁻¹ (Multiplicative.ofAdd t)).toAdd
    rw [ofAdd_toAdd] at hl
    rw [hl]
    exact iff_of_true (neg_neg_of_pos hp) (.inr hk)

/-- The convergence inequalities split into those for the previous product and the
single inequality for the translated character. -/
theorem MapsRoot.inConvergenceCone_mul_iff [Finite B.W] (h : R.MapsRoot x i j)
    (ht : R.IsRegularPositive t) (hs : R.inversions s = {j})
    (n : B.WeylRepresentative) (hn : n.classOf = x) (χ : B.UnramifiedCharacter) :
    R.InConvergenceCone χ (s * x) ↔
      R.InConvergenceCone χ x ∧ ‖R.z (n.translate χ) j‖ < 1 := by
  rw [h.z_translate n hn]
  unfold InConvergenceCone
  rw [h.inversions_mul ht hs, Finset.forall_mem_insert, and_comm]

/-- The factor extracted by a length-increasing step uses the translated character. -/
theorem MapsRoot.c_mul [Finite B.W] (h : R.MapsRoot x i j) (ht : R.IsRegularPositive t)
    (hs : R.inversions s = {j}) (hk : R.kind i = R.kind j)
    (n : B.WeylRepresentative) (hn : n.classOf = x) (χ : B.UnramifiedCharacter) :
    R.c χ (s * x) = R.c χ x * R.rankOneC j (R.z (n.translate χ) j) := by
  have he (z : ℂ) : R.rankOneC i z = R.rankOneC j z := by unfold rankOneC; rw [hk]
  unfold c
  rw [h.inversions_mul ht hs, Finset.prod_insert (h.notMem_inversions ht),
    mul_comm, h.z_translate n hn, he]

theorem IsRegularPositive.c_one (ht : R.IsRegularPositive t) (χ : B.UnramifiedCharacter) :
    R.c χ 1 = 1 := by rw [c, ht.inversions_one, Finset.prod_empty]

end Langlands.BaseChange.Unitary.PrincipalSeries.RootData
