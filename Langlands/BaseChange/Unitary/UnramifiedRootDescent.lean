import Langlands.BaseChange.Unitary.RationalBorelSimpleBase

/-! # Descent and transport of roots in unramified coordinates -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RootData

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {T : TorusCoordinates B} (R : RootData T)

/-- The additive form of the action on the valuation lattice. -/
def actLattice (w : B.W) : T.Lattice ≃+ T.Lattice := (R.action w).toAdditive

@[simp] theorem actLattice_one (x : T.Lattice) : R.actLattice 1 x = x := by
  unfold actLattice
  rw [map_one]
  rfl

theorem actLattice_mul (w v : B.W) (x : T.Lattice) :
    R.actLattice (w * v) x = R.actLattice w (R.actLattice v x) := by
  unfold actLattice
  rw [map_mul]
  rfl

@[simp] theorem actLattice_inv (w : B.W) (x : T.Lattice) :
    R.actLattice w⁻¹ (R.actLattice w x) = x := by
  rw [← actLattice_mul, inv_mul_cancel, actLattice_one]

@[simp] theorem actLattice_apply_inv (w : B.W) (x : T.Lattice) :
    R.actLattice w (R.actLattice w⁻¹ x) = x := by
  rw [← actLattice_mul, mul_inv_cancel, actLattice_one]

theorem actLattice_reflection (i : Fin R.count) (x : T.Lattice) :
    R.actLattice (R.reflection i) x = x - R.root i x • R.coroot i := R.reflection_action i x

theorem mem_inversions (w : B.W) (i : Fin R.count) :
    i ∈ R.inversions w ↔ ∃ j, ∀ x, R.root i (R.actLattice w⁻¹ x) = -R.root j x := by
  simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

variable {τ : T.Lattice} (hp : R.IsRegularPositive τ)

include hp in
theorem inversion_sign (w : B.W) (i : Fin R.count) :
    (i ∈ R.inversions w ↔ R.root i (R.actLattice w⁻¹ τ) < 0) ∧
    (i ∉ R.inversions w ↔ 0 < R.root i (R.actLattice w⁻¹ τ)) := by
  have hn : R.root i (R.actLattice w⁻¹ τ) ≠ 0 := by
    obtain ⟨j, h | h⟩ := R.root_action w⁻¹ i
    · exact (h τ).trans_ne (hp j).ne'
    · exact (h τ).trans_ne (neg_ne_zero.mpr (hp j).ne')
  suffices h : i ∈ R.inversions w ↔ R.root i (R.actLattice w⁻¹ τ) < 0 from
    ⟨h, by rw [not_congr h, not_lt, le_iff_lt_or_eq, or_iff_left hn.symm]⟩
  rw [mem_inversions]
  constructor
  · rintro ⟨j, h⟩
    rw [h]
    exact neg_neg_of_pos (hp j)
  · intro h
    obtain ⟨j, hj | hj⟩ := R.root_action w⁻¹ i
    · exact ((hp j).not_ge ((hj τ).symm.trans_le h.le)).elim
    · exact ⟨j, hj⟩

include hp in
/-- A root of least positive height among the inversions is simple. -/
theorem simple_of_inversions_nonempty (w : B.W) (h : (R.inversions w).Nonempty) :
    ∃ i ∈ R.simple, i ∈ R.inversions w := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ (fun j => R.root j τ) h
  refine ⟨i, (R.simple_iff i).mpr ?_, hi⟩
  rintro ⟨j, l, he⟩
  have hj : j ∉ R.inversions w := by
    intro hj
    have := hmin j hj
    rw [he, AddMonoidHom.add_apply] at this
    exact (not_le_of_gt (lt_add_of_pos_right _ (hp l))) this
  have hl : l ∉ R.inversions w := by
    intro hl
    have := hmin l hl
    rw [he, AddMonoidHom.add_apply] at this
    exact (not_le_of_gt (lt_add_of_pos_left _ (hp j))) this
  have hh := (R.inversion_sign hp w i).1.mp hi
  rw [he, AddMonoidHom.add_apply] at hh
  exact hh.not_ge (add_pos ((R.inversion_sign hp w j).2.mp hj)
    ((R.inversion_sign hp w l).2.mp hl)).le

theorem exists_inverse_inversion {w : B.W} {i : Fin R.count} (hi : i ∈ R.inversions w) :
    ∃ j, ∀ x, R.root j (R.actLattice w x) = -R.root i x := by
  obtain ⟨j, hj⟩ := (R.mem_inversions w i).mp hi
  refine ⟨j, fun x => ?_⟩
  have h := hj (R.actLattice w x)
  rw [actLattice_inv] at h
  exact neg_eq_iff_eq_neg.mp h.symm

include hp in
/-- Left multiplication by a simple reflection at an inverse inversion removes precisely
one index from the inversion set. -/
theorem inversions_mul_simple {w : B.W} {j l : Fin R.count}
    (hs : R.inversions (R.reflection j) = {j})
    (he : ∀ x, R.root l (R.actLattice w⁻¹ x) = -R.root j x) :
    R.inversions (R.reflection j * w) = (R.inversions w).erase l := by
  ext m
  rw [Finset.mem_erase, (R.inversion_sign hp _ _).1, mul_inv_rev, actLattice_mul]
  by_cases hm : m = l
  · subst m
    have hj := (R.inversion_sign hp (R.reflection j) j).1.mp (by simp [hs])
    rw [he]
    simp [hj.le]
  have hn : ∀ x, R.root j (R.actLattice w x) = -R.root l x := by
    intro x
    have h := he (R.actLattice w x)
    rw [actLattice_inv] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  rw [and_iff_right hm, (R.inversion_sign hp _ _).1]
  obtain ⟨a, ha⟩ := R.root_action w⁻¹ m
  have haj : a ≠ j := by
    rintro rfl
    rcases ha with ha | ha
    · have h := ha (R.actLattice w τ)
      change R.root m (R.actLattice w⁻¹ (R.actLattice w τ)) = R.root a (R.actLattice w τ) at h
      rw [actLattice_inv, hn] at h
      exact (hp m).not_ge (h.trans_le (neg_nonpos.mpr (hp l).le))
    · apply hm
      apply R.root_injective
      apply AddMonoidHom.ext
      intro x
      have h := ha (R.actLattice w x)
      change R.root m (R.actLattice w⁻¹ (R.actLattice w x)) = -R.root a (R.actLattice w x) at h
      rwa [actLattice_inv, hn, neg_neg] at h
  have hpos := (R.inversion_sign hp (R.reflection j) a).2.mp (by simp [hs, haj])
  rcases ha with ha | ha
  · change ∀ x, R.root m (R.actLattice w⁻¹ x) = R.root a x at ha
    rw [ha, ha, iff_of_false hpos.not_gt (hp a).not_gt]
  · change ∀ x, R.root m (R.actLattice w⁻¹ x) = -R.root a x at ha
    rw [ha, ha, neg_neg_iff_pos, neg_neg_iff_pos]
    exact iff_of_true hpos (hp a)

include hp in
/-- Minimize the number of inversions while retaining the specified inversion. -/
theorem exists_simple_transport [Finite B.W]
    (hs : ∀ j ∈ R.simple, R.inversions (R.reflection j) = {j}) (i : Fin R.count) :
    ∃ j ∈ R.simple, ∃ w : B.W, ∀ x, R.root j (R.actLattice w x) = R.root i x := by
  have hself : i ∈ R.inversions (R.reflection i) := by
    rw [R.mem_inversions]
    refine ⟨i, fun x => ?_⟩
    rw [show R.root i (R.actLattice (R.reflection i)⁻¹ x) = _ from
      RationalRootModel.root_reflection_inv R i i x, R.coroot_pairing]
    ring
  obtain ⟨w, hw, hmin⟩ := Set.exists_min_image {w | i ∈ R.inversions w}
    (fun w => (R.inversions w).card) (Set.toFinite _) ⟨_, hself⟩
  obtain ⟨a, ha⟩ := R.exists_inverse_inversion (i := i) (w := w) hw
  have hw' : (R.inversions w⁻¹).Nonempty := by
    refine ⟨a, (R.mem_inversions _ _).mpr ⟨i, ?_⟩⟩
    rwa [inv_inv]
  obtain ⟨j, hj, hj'⟩ := R.simple_of_inversions_nonempty hp _ hw'
  obtain ⟨l, hl⟩ := R.exists_inverse_inversion hj'
  have hl' : l ∈ R.inversions w := (R.mem_inversions _ _).mpr ⟨j, hl⟩
  have hil : i = l := by
    by_contra hne
    have he := R.inversions_mul_simple hp (hs j hj) hl
    have h := hmin (R.reflection j * w) (show i ∈ R.inversions (R.reflection j * w) by
      rw [he, Finset.mem_erase]
      exact ⟨hne, hw⟩)
    rw [he] at h
    exact (Finset.card_erase_lt_of_mem hl').not_ge h
  subst l
  refine ⟨j, hj, R.reflection j * w, fun x => ?_⟩
  have h := hl (R.actLattice w x)
  rw [actLattice_inv] at h
  rw [actLattice_mul, actLattice_reflection, map_sub, map_zsmul, smul_eq_mul,
    R.coroot_pairing, h]
  ring

/-- Transporting a root also transports its coroot. The product of two reflections for
one root acts by a shear, which must be trivial because the Weyl group is finite. -/
theorem transport_coroot [Finite B.W] (hinj : Function.Injective R.action)
    {w : B.W} {i j : Fin R.count} (h : ∀ x, R.root j (R.actLattice w x) = R.root i x) :
    R.actLattice w (R.coroot i) = R.coroot j ∧ w * R.reflection i * w⁻¹ = R.reflection j := by
  let v := w * R.reflection i * w⁻¹
  let c := R.actLattice w (R.coroot i)
  have hv (x : T.Lattice) : R.actLattice v x = x - R.root j x • c := by
    have hx := (h (R.actLattice w⁻¹ x)).symm
    rw [actLattice_apply_inv] at hx
    unfold v c
    rw [actLattice_mul, actLattice_mul, actLattice_reflection, hx, map_sub, map_zsmul,
      actLattice_apply_inv]
  let g := v * R.reflection j
  let d := c - R.coroot j
  have hd : R.root j d = 0 := by
    unfold d c
    rw [map_sub, h, R.coroot_pairing, R.coroot_pairing, sub_self]
  have hg (x : T.Lattice) : R.actLattice g x = x + R.root j x • d := by
    unfold g d
    rw [actLattice_mul, hv, actLattice_reflection, map_sub, map_zsmul, smul_eq_mul,
      R.coroot_pairing, show R.root j x - R.root j x * 2 = -R.root j x by ring,
      neg_smul, smul_sub]
    abel
  have hpow (m : ℕ) : R.actLattice (g ^ m) (R.coroot j) = R.coroot j + m • ((2 : ℤ) • d) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', actLattice_mul, ih, hg, map_add, map_nsmul, map_zsmul, hd,
        smul_zero, smul_zero, add_zero, R.coroot_pairing, succ_nsmul, add_assoc]
  obtain ⟨m, hm, hm'⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
  have he := hpow m
  rw [hm', actLattice_one] at he
  have h0 : m • ((2 : ℤ) • d) = 0 := add_left_cancel ((add_zero _).trans he).symm
  have hc : c = R.coroot j := by
    apply sub_eq_zero.mp
    change d = 0
    funext a
    have hz := congrFun h0 a
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, smul_eq_mul] at hz
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))).resolve_left
      (by decide)
  refine ⟨hc, hinj ?_⟩
  apply MulEquiv.ext
  intro x
  apply Multiplicative.toAdd.injective
  change R.actLattice v x.toAdd = R.actLattice (R.reflection j) x.toAdd
  rw [hv, hc, actLattice_reflection]

end Langlands.BaseChange.Unitary.PrincipalSeries.RootData
