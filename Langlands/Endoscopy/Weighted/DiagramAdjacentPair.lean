import Langlands.Endoscopy.Weighted.DiagramRestrictionFibre

/-! # Cartan entries and adjacent roots in a restriction fibre -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient
open Nonstandard DiagramCentersProof Function
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (hb : T.θ.indexEquiv '' D.simple = D.simple)

section
variable [Fintype D.I]

/-- The ambient roots having the same restriction as `i`. -/
def fibre (i : D.I) : Finset D.I :=
  Finset.univ.filter fun j => diagramRestriction C j = diagramRestriction C i

@[simp] theorem mem_fibre {i j : D.I} :
    j ∈ C.fibre i ↔ diagramRestriction C j = diagramRestriction C i := by simp [fibre]

include hb

theorem fibre_column_eq (i : D.I) {b : D.I} (hb' : b ∈ C.fibre i) :
    ∑ a ∈ C.fibre i, D.datum.pairing a b = ∑ a ∈ C.fibre i, D.datum.pairing a i := by
  obtain ⟨k,rfl⟩ := ((C.sameCycle_iff hb).mpr (C.mem_fibre.mp hb').symm).exists_nat_pow_eq
  change ∑ a ∈ C.fibre i, D.datum.pairing a (T.θ.indexEquiv^[k] i) = _
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    refine Eq.trans ?_ (ih (C.mem_fibre.mpr (C.restrict_iterate i k)))
    symm
    refine Finset.sum_equiv T.θ.indexEquiv ?_ ?_
    · intro a
      rw [mem_fibre, mem_fibre, show diagramRestriction C (T.θ.indexEquiv a) =
        diagramRestriction C a from C.restrict_iterate a 1]
    · intro a _
      exact T.θ.toHom.pairing.symm

theorem fibre_column_pos (i : D.I) : 0 < ∑ a ∈ C.fibre i, D.datum.pairing a i := by
  let s := ∑ j ∈ C.fibre i, D.datum.root j
  have hs : s ≠ 0 := by
    obtain ⟨y,hy⟩ := C.regular_fixed hb
    intro e
    have h : D.datum.toLinearMap s (C.g y) = (C.fibre i).card • diagramRestriction C i y := by
      unfold s
      rw [← Finset.sum_const, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j hj => DFunLike.congr_fun (C.mem_fibre.mp hj) y
    rw [e, map_zero, LinearMap.zero_apply, nsmul_eq_mul] at h
    have hc := Finset.card_pos.mpr (show (C.fibre i).Nonempty from ⟨i,C.mem_fibre.mpr rfl⟩)
    exact mul_ne_zero (Int.ofNat_ne_zero.mpr hc.ne') (hy i) h.symm
  have hspan : s ∈ D.datum.rootSpan ℤ :=
    Submodule.sum_mem _ fun j _ => Submodule.subset_span (Set.mem_range_self _)
  have hp := D.datum.rootForm_pos_of_ne_zero hspan hs
  by_contra! hn
  apply hp.not_ge
  unfold s
  rw [map_sum (D.datum.RootForm _)]
  refine Finset.sum_nonpos fun b hb' => ?_
  have hn' := (C.fibre_column_eq hb i hb').le.trans hn
  have hneg := mul_nonpos_of_nonpos_of_nonneg hn' (D.datum.zero_le_rootForm (D.datum.root b))
  rw [Finset.sum_mul] at hneg
  refine nonpos_of_mul_nonpos_right ?_ (show (0 : ℤ) < 2 by decide)
  rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) hneg
  exact (D.datum.posRootForm ℤ).two_mul_apply_root_root a b

end

include hb

theorem fibre_pairing_nonpos {a c : D.I} (e : diagramRestriction C c = diagramRestriction C a)
    (h : c ≠ a) : D.datum.pairing c a ≤ 0 := by
  let := Fintype.ofFinite D.I
  by_contra! hp
  have hp' : 0 < D.datum.pairingIn ℤ c a := by
    rw [← D.datum.algebraMap_pairingIn ℤ] at hp
    exact hp
  obtain ⟨d,hd⟩ := D.datum.root_sub_root_mem_of_pairingIn_pos hp' h
  obtain ⟨y,hy⟩ := C.regular_fixed hb
  apply hy d
  change D.datum.toLinearMap (D.datum.root d) (C.g y) = 0
  rw [hd, map_sub, LinearMap.sub_apply]
  change diagramRestriction C c y - diagramRestriction C a y = 0
  rw [e,sub_self]

theorem fibre_pairing_ge {a c : D.I} (e : diagramRestriction C c = diagramRestriction C a)
    (h : c ≠ a) : -1 ≤ D.datum.pairing c a := by
  let := Fintype.ofFinite D.I
  have hp := C.fibre_column_pos hb a
  have ha : a ∈ C.fibre a := C.mem_fibre.mpr rfl
  have hc : c ∈ (C.fibre a).erase a := Finset.mem_erase.mpr ⟨h, C.mem_fibre.mpr e⟩
  rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hc, D.datum.pairing_same] at hp
  have hn : ∑ d ∈ ((C.fibre a).erase a).erase c, D.datum.pairing d a ≤ 0 := by
    refine Finset.sum_nonpos fun d hd => ?_
    obtain ⟨hd',hd''⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hd)
    exact C.fibre_pairing_nonpos hb (C.mem_fibre.mp hd'') hd'
  omega

/-- A sum of two roots in the same fibre can only come from an adjacent pair. -/
theorem pairing_of_fibre_sum {a c b : D.I} (e : diagramRestriction C c = diagramRestriction C a)
    (hs : D.datum.root b = D.datum.root a + D.datum.root c) : D.datum.pairing c a = -1 := by
  have h : c ≠ a := by
    intro he
    subst c
    have : HasUniqueDiv D.X := .of_isTorsionFree ℤ D.X
    exact D.datum.nsmul_notMem_range_root (i := a) (n := 2) ⟨b,by rw [two_smul,hs]⟩
  have hn : D.datum.pairing c a ≠ 0 := by
    intro hz
    obtain ⟨y,hy⟩ := C.regular_fixed hb
    apply hy (D.datum.reflectionPerm a b)
    change D.datum.toLinearMap (D.datum.root _) (C.g y) = 0
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root,
      RootPairing.pairing_eq_add_of_root_eq_add hs, hz, add_zero, D.datum.pairing_same, hs,
      two_smul, add_sub_add_left_eq_sub, map_sub, LinearMap.sub_apply]
    change diagramRestriction C c y - diagramRestriction C a y = 0
    rw [e, sub_self]
  have := C.fibre_pairing_ge hb e h
  have := C.fibre_pairing_nonpos hb e h
  omega

theorem coroot_of_fibre_sum {a c b : D.I} (e : diagramRestriction C c = diagramRestriction C a)
    (hs : D.datum.root b = D.datum.root a + D.datum.root c) :
    D.datum.coroot b = D.datum.coroot a + D.datum.coroot c := by
  have hca := C.pairing_of_fibre_sum hb e hs
  have hac := C.pairing_of_fibre_sum hb e.symm (hs.trans (add_comm _ _))
  have hr : b = D.datum.reflectionPerm a c := by
    apply D.datum.root.injective
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, hca,
      neg_one_smul,sub_neg_eq_add,hs,add_comm]
  rw [hr, RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot, hac,
    neg_one_smul, sub_neg_eq_add, add_comm]

/-- A root whose restriction is twice that of `i` is the sum of two adjacent
roots over `i`. Their coroots sum to its coroot. -/
theorem double_fibre_pair {i j : D.I}
    (he : ∀ y, diagramRestriction C j y = 2 * diagramRestriction C i y) :
    ∃ a c, diagramRestriction C a = diagramRestriction C i ∧
      diagramRestriction C c = diagramRestriction C i ∧ D.datum.pairing c a = -1 ∧
      D.datum.root j = D.datum.root a + D.datum.root c ∧
      D.datum.coroot j = D.datum.coroot a + D.datum.coroot c := by
  let := Fintype.ofFinite D.I
  obtain ⟨a,b,ha,hj,hp⟩ := C.positive_pair hb (i := i) (j := j) (m := 2) (by decide)
    (by simpa using he)
  have hab : a ≠ b := by
    obtain ⟨y,hy⟩ := C.regular_fixed hb
    intro h
    have hx := C.restrict_cycle ha
    rw [h, C.restrict_cycle hj] at hx
    have := he y
    rw [hx] at this
    apply hy i
    omega
  obtain ⟨d,hd⟩ := D.datum.root_sub_root_mem_of_pairingIn_pos hp hab
  let c := D.datum.reflectionPerm d d
  have hs : D.datum.root b = D.datum.root a + D.datum.root c := by
    unfold c
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hd]
    abel
  have hc : diagramRestriction C c = diagramRestriction C i := by
    ext y
    have h : diagramRestriction C b y = diagramRestriction C a y + diagramRestriction C c y := by
      change D.datum.toLinearMap (D.datum.root b) (C.g y) = _
      rw [hs, map_add, LinearMap.add_apply]
      rfl
    rw [C.restrict_cycle hj, C.restrict_cycle ha, he] at h
    omega
  have lift (k : ℕ) : D.datum.root (T.θ.indexEquiv^[k] b) =
      D.datum.root (T.θ.indexEquiv^[k] a) + D.datum.root (T.θ.indexEquiv^[k] c) := by
    induction k with
    | zero => exact hs
    | succ k ih =>
      simp only [iterate_succ_apply', ← T.θ.toHom.root_weightMap_apply, ih, map_add]
  obtain ⟨k,rfl⟩ := hj.symm.exists_nat_pow_eq
  have h₁ := (C.restrict_iterate a k).trans (C.restrict_cycle ha)
  have h₂ := (C.restrict_iterate c k).trans hc
  have e := h₂.trans h₁.symm
  exact ⟨_, _, h₁, h₂, C.pairing_of_fibre_sum hb e (lift k), lift k,
    C.coroot_of_fibre_sum hb e (lift k)⟩

end Langlands.Endoscopy.Weighted.DiagramAmbient
