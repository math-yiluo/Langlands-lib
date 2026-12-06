import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerDimensionStatement
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # The finite orbit count for Kazhdan–Patterson Corollary I.3.6

Subtract `ρ` and take the set of residues of the coordinates. The equivalence on free
vectors becomes translation of fixed-size subsets of `ZMod n` by the subgroup killed by
`(2c + 1)r - 1`. Summing the residues of a subset shows that its stabilizer is trivial.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

private def dotResidue (n : ℕ) {r : ℕ} (m : Fin r → ℤ) (i : Fin r) : ZMod n :=
  (m i - kpWhittakerRho r i : ℤ)

private theorem cast_sub_dotAction (n : ℕ) {r : ℕ} (x y : Fin r → ℤ)
    (w : Equiv.Perm (Fin r)) (i : Fin r) :
    ((y i - kpDotAction w x i : ℤ) : ZMod n) =
      dotResidue n y i - dotResidue n x (w.symm i) := by
  simp only [kpDotAction, dotResidue, Int.cast_add, Int.cast_sub]
  abel

private theorem free_iff_injective (n : ℕ) {r : ℕ} (m : Fin r → ℤ) :
    IsKPFreeDotOrbit n m ↔ Function.Injective (dotResidue n m) := by
  have fixed (w : Equiv.Perm (Fin r)) :
      (∀ i, (n : ℤ) ∣ kpDotAction w m i - m i) ↔
        ∀ i, dotResidue n m (w.symm i) = dotResidue n m i := by
    refine forall_congr' fun i => ?_
    rw [← Int.dvd_neg, neg_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      cast_sub_dotAction, sub_eq_zero, eq_comm]
  constructor
  · intro h i j hij
    have hswap : Equiv.swap i j = (1 : Equiv.Perm (Fin r)) := h _ ((fixed _).mpr (by
      intro k
      rw [Equiv.symm_swap]
      by_cases hki : k = i
      · subst k
        simpa using hij.symm
      by_cases hkj : k = j
      · subst k
        simpa using hij
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]))
    simpa using (congrArg (fun w : Equiv.Perm (Fin r) => w i) hswap).symm
  · intro hinj w hw
    apply Equiv.ext
    intro i
    simpa using (hinj ((fixed w).mp hw (w i))).symm

private def translationSubgroup (r n : ℕ) (c : ℤ) : AddSubgroup (ZMod n) :=
  (AddMonoidHom.mulLeft (((2 * c + 1) * (r : ℤ) - 1 : ℤ) : ZMod n)).ker

private theorem mem_translationSubgroup_iff {r n : ℕ} {c : ℤ} {a : ZMod n} :
    a ∈ translationSubgroup r n c ↔ (2 * (c : ZMod n) + 1) * ((r : ZMod n) * a) = a := by
  change (((2 * c + 1) * (r : ℤ) - 1 : ℤ) : ZMod n) * a = 0 ↔ _
  push_cast
  rw [sub_mul, one_mul, sub_eq_zero, mul_assoc]

private theorem lattice_iff_translation (n : ℕ) (c : ℤ) {r : ℕ} (f : Fin r → ℤ) :
    IsKPWhittakerLatticeVector n c f ↔
      ∃ a : translationSubgroup r n c, ∀ j, (f j : ZMod n) = (a : ZMod n) := by
  let scale : ZMod n := 2 * (c : ZMod n) + 1
  have lattice_iff : IsKPWhittakerLatticeVector n c f ↔
      ∀ j, (f j : ZMod n) = scale * ∑ k, (f k : ZMod n) := by
    simp only [IsKPWhittakerLatticeVector, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one, Int.cast_sum,
      sub_eq_zero, scale]
  rw [lattice_iff]
  constructor
  · intro h
    let a : ZMod n := scale * ∑ k, (f k : ZMod n)
    have ha (j : Fin r) : (f j : ZMod n) = a := h j
    have hsum : (∑ k, (f k : ZMod n)) = (r : ZMod n) * a := by
      simp only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmem : a ∈ translationSubgroup r n c := mem_translationSubgroup_iff.mpr (by
      change scale * ((r : ZMod n) * a) = a
      rw [← hsum])
    exact ⟨⟨a, hmem⟩, ha⟩
  · rintro ⟨a, ha⟩ j
    have hmem := mem_translationSubgroup_iff.mp a.property
    simpa only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using hmem.symm

private abbrev ResidueSubset (r n : ℕ) := {s : Finset (ZMod n) // s.card = r}

open scoped Pointwise in
private instance residueSubsetAddAction (r n : ℕ) (c : ℤ) :
    AddAction (translationSubgroup r n c) (ResidueSubset r n) where
  vadd a s := ⟨(a : ZMod n) +ᵥ s.val, by
    simp only [Finset.vadd_finset_def, vadd_eq_add,
      Finset.card_image_of_injective _ (add_right_injective _)]
    exact s.property⟩
  zero_vadd s := Subtype.ext (zero_vadd (ZMod n) s.val)
  add_vadd a b s := Subtype.ext (add_vadd (a : ZMod n) (b : ZMod n) s.val)

private def residueSubset {r n : ℕ} (x : {m : Fin r → ℤ // IsKPFreeDotOrbit n m}) :
    ResidueSubset r n :=
  ⟨Finset.univ.image (dotResidue n x.val), by
    rw [Finset.card_image_of_injective _ ((free_iff_injective n x.val).mp x.property),
      Finset.card_univ, Fintype.card_fin]⟩

private theorem residueSubset_surjective (r n : ℕ) [NeZero n] :
    Function.Surjective (residueSubset (r := r) (n := n)) := by
  intro s
  let e : Fin r ≃ s.val := s.val.equivFinOfCardEq s.property |>.symm
  let m (i : Fin r) : ℤ := ((e i : ZMod n).val : ℤ) + kpWhittakerRho r i
  have he (i : Fin r) : dotResidue n m i = (e i : ZMod n) := by
    simp [dotResidue, m]
  have hm : IsKPFreeDotOrbit n m := (free_iff_injective n m).mpr (by
    intro i j hij
    rw [he, he] at hij
    exact e.injective (Subtype.ext hij))
  refine ⟨⟨m, hm⟩, Subtype.ext ?_⟩
  ext b
  simp only [residueSubset, Finset.mem_image, Finset.mem_univ, true_and, he]
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).property
  · intro hb
    exact ⟨e.symm ⟨b, hb⟩, congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)⟩

private theorem image_eq_iff_permute {r : ℕ} {A : Type*} [DecidableEq A] {f g : Fin r → A}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Finset.univ.image f = Finset.univ.image g ↔
      ∃ w : Equiv.Perm (Fin r), ∀ i, g i = f (w.symm i) := by
  constructor
  · intro h
    have hrange : Set.range f = Set.range g := by
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
        congrArg (fun s : Finset A => (s : Set A)) h
    let e := (Equiv.ofInjective f hf).trans (Equiv.subtypeEquivRight (fun b => by rw [hrange]))
    let w : Equiv.Perm (Fin r) := e.trans (Equiv.ofInjective g hg).symm
    have hw (j : Fin r) : g (w j) = f j := Equiv.apply_ofInjective_symm hg (e j)
    exact ⟨w, fun i => by simpa only [Equiv.apply_symm_apply] using hw (w.symm i)⟩
  · rintro ⟨w, hw⟩
    have heq : g = f ∘ w.symm := funext hw
    rw [heq, ← Finset.image_image, Finset.image_univ_of_surjective w.symm.surjective]

open scoped Pointwise in
private theorem dotOrbitImageRel_iff (r n : ℕ) (c : ℤ)
    (x y : {m : Fin r → ℤ // IsKPFreeDotOrbit n m}) :
    KPDotOrbitImageRel n c x y ↔
      AddAction.orbitRel (translationSubgroup r n c) (ResidueSubset r n)
        (residueSubset x) (residueSubset y) := by
  have translate (a : translationSubgroup r n c) : a +ᵥ residueSubset x = residueSubset y ↔
      ∃ w : Equiv.Perm (Fin r), ∀ i,
        dotResidue n y.val i - dotResidue n x.val (w.symm i) = (a : ZMod n) := by
    rw [← Subtype.val_inj]
    change (a : ZMod n) +ᵥ (Finset.univ.image (dotResidue n x.val)) =
      Finset.univ.image (dotResidue n y.val) ↔ _
    rw [Finset.vadd_finset_def, Finset.image_image]
    change Finset.univ.image (fun i => (a : ZMod n) + dotResidue n x.val i) =
      Finset.univ.image (dotResidue n y.val) ↔ _
    have hx : Function.Injective (fun i => (a : ZMod n) + dotResidue n x.val i) :=
      (add_right_injective _).comp ((free_iff_injective n x.val).mp x.property)
    rw [image_eq_iff_permute hx ((free_iff_injective n y.val).mp y.property)]
    simp only [sub_eq_iff_eq_add', add_comm]
  rw [AddAction.orbitRel_apply, AddAction.mem_orbit_symm, AddAction.mem_orbit_iff]
  simp only [KPDotOrbitImageRel, lattice_iff_translation, Pi.sub_apply, cast_sub_dotAction,
    translate]
  exact exists_comm

private def dotOrbitImageEquiv (r n : ℕ) [NeZero n] (c : ℤ) :
    Quot (KPDotOrbitImageRel (r := r) n c) ≃
      AddAction.orbitRel.Quotient (translationSubgroup r n c) (ResidueSubset r n) := by
  let f := Quot.lift (fun x => Quotient.mk _ (residueSubset x)) fun x y h =>
    Quotient.sound ((dotOrbitImageRel_iff r n c x y).mp h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y h => ?_))
    exact Quot.sound ((dotOrbitImageRel_iff r n c x y).mpr (Quotient.exact h))
  · intro b
    refine Quotient.inductionOn b (fun s => ?_)
    obtain ⟨x, rfl⟩ := residueSubset_surjective r n s
    exact ⟨Quot.mk _ x, rfl⟩

open scoped Pointwise in
private theorem translation_eq_zero {r n : ℕ} {c : ℤ}
    (a : translationSubgroup r n c) (s : ResidueSubset r n) (h : a +ᵥ s = s) : a = 0 := by
  have hsum := congrArg (fun t : ResidueSubset r n => ∑ z ∈ t.val, z) h
  change (∑ z ∈ (a : ZMod n) +ᵥ s.val, z) = ∑ z ∈ s.val, z at hsum
  have hmap : (a : ZMod n) +ᵥ s.val = s.val.map (Equiv.addLeft (a : ZMod n)).toEmbedding := by
    rw [Finset.vadd_finset_def, Finset.map_eq_image]
    rfl
  rw [hmap, Finset.sum_map] at hsum
  have hz : (r : ZMod n) * (a : ZMod n) = 0 := by
    apply add_right_cancel (b := ∑ z ∈ s.val, z)
    calc
      _ = ∑ z ∈ s.val, ((a : ZMod n) + z) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, s.property, nsmul_eq_mul]
      _ = ∑ z ∈ s.val, z := hsum
      _ = _ := (zero_add _).symm
  apply Subtype.ext
  simpa only [AddSubgroup.coe_zero, hz, mul_zero] using
    (mem_translationSubgroup_iff.mp a.property).symm

private def translationEquivOrbit {r n : ℕ} {c : ℤ} (s : ResidueSubset r n) :
    (translationSubgroup r n c) ≃ AddAction.orbit (translationSubgroup r n c) s := by
  refine Equiv.ofBijective (fun a => ⟨a +ᵥ s, ⟨a, rfl⟩⟩) ⟨?_, ?_⟩
  · intro a b h
    have hs : a +ᵥ s = b +ᵥ s := congrArg Subtype.val h
    have hfix : (a - b) +ᵥ s = s := by
      rw [sub_eq_add_neg, add_comm, add_vadd, hs, neg_vadd_vadd]
    exact sub_eq_zero.mp (translation_eq_zero _ _ hfix)
  · rintro ⟨_, a, rfl⟩
    exact ⟨a, rfl⟩

private theorem card_residueSubset (r n : ℕ) [NeZero n] :
    Nat.card (ResidueSubset r n) = n.choose r := by
  let e : ResidueSubset r n ≃ (Finset.univ : Finset (ZMod n)).powersetCard r :=
    Equiv.subtypeEquivRight (fun s => by simp)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, ZMod.card]

private theorem card_translationSubgroup (r n : ℕ) [NeZero n] (c : ℤ) :
    Nat.card (translationSubgroup r n c) = (n : ℤ).gcd ((2 * c + 1) * (r : ℤ) - 1) := by
  let k := (2 * c + 1) * (r : ℤ) - 1
  have hker : translationSubgroup r n c = (nsmulAddMonoidHom k.natAbs : ZMod n →+ ZMod n).ker := by
    ext a
    change (k : ZMod n) * a = 0 ↔ k.natAbs • a = 0
    rw [← zsmul_eq_mul]
    rcases Int.natAbs_eq k with h | h <;> conv_lhs => rw [h]
    · rw [natCast_zsmul]
    · rw [neg_zsmul, natCast_zsmul, neg_eq_zero]
  rw [hker, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card]
  rfl

/-- The number of free dot-orbit images times the order of the scalar translation group
is the number of `r`-element subsets of `ℤ/nℤ`. -/
theorem kpFreeDotOrbitImageCount_mul_gcd (r n : ℕ) [NeZero n] (c : ℤ) :
    kpFreeDotOrbitImageCount r n c * ((n : ℤ).gcd ((2 * c + 1) * (r : ℤ) - 1)) =
      n.choose r := by
  let C := translationSubgroup r n c
  let Ω := AddAction.orbitRel.Quotient C (ResidueSubset r n)
  let e : ResidueSubset r n ≃ Ω × C :=
    (AddAction.selfEquivSigmaOrbits C (ResidueSubset r n)).trans
      ((Equiv.sigmaCongrRight fun o : Ω => (translationEquivOrbit o.out).symm).trans
        (Equiv.sigmaEquivProd Ω C))
  have hcount : kpFreeDotOrbitImageCount r n c = Nat.card Ω := Nat.card_congr (dotOrbitImageEquiv r n c)
  rw [hcount, ← card_translationSubgroup, ← Nat.card_prod, ← Nat.card_congr e, card_residueSubset]

private theorem lt_choose_of_two_le {n r : ℕ} (hr : 2 ≤ r) (hrn : r + 2 ≤ n) :
    n < n.choose r := by
  have choose_two_le {s : ℕ} (hs : 2 ≤ s) (hhalf : s ≤ n / 2) :
      n.choose 2 ≤ n.choose s := by
    induction s, hs using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hchoose : n.choose 2 ≤ n.choose r := by
    by_cases hhalf : r ≤ n / 2
    · exact choose_two_le hr hhalf
    rw [← Nat.choose_symm (show r ≤ n by omega)]
    exact choose_two_le (by omega) (by omega)
  have hn : n < n.choose 2 := by
    rw [Nat.choose_two_right]
    have hmul := Nat.mul_le_mul_left n (show 3 ≤ n - 1 by omega)
    rw [Nat.mul_comm n 3] at hmul
    omega
  exact hn.trans_le hchoose

/-- The finite criterion for a singleton free dot-orbit image set in matrix size at least two. -/
def KPFreeDotOrbitImageCountCriterion : Prop :=
  ∀ (r n : ℕ) [NeZero n] (c : ℤ), 2 ≤ r →
    (kpFreeDotOrbitImageCount r n c = 1 ↔
      (r + 1 = n ∧ (n : ℤ) ∣ 2 * (c + 1)) ∨ r = n)

/-- The finite criterion in Kazhdan–Patterson Corollary I.3.6. -/
theorem kpFreeDotOrbitImageCount_eq_one_iff : KPFreeDotOrbitImageCountCriterion := by
  intro r n _ c hr
  let k : ℤ := (2 * c + 1) * (r : ℤ) - 1
  let g : ℕ := (n : ℤ).gcd k
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hgd : g ∣ n := Nat.gcd_dvd_left n k.natAbs
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left k.natAbs hn
  have hcount : kpFreeDotOrbitImageCount r n c * g = n.choose r :=
    kpFreeDotOrbitImageCount_mul_gcd r n c
  have hchoose : kpFreeDotOrbitImageCount r n c = 1 ↔ n.choose r = g := by
    constructor
    · intro h
      simpa only [h, one_mul] using hcount.symm
    · intro h
      apply Nat.eq_of_mul_eq_mul_right hgpos
      rw [one_mul, hcount, h]
  rw [hchoose]
  by_cases heq : r = n
  · subst r
    simp only [Nat.choose_self, or_true, iff_true]
    have hgd_n : (g : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hgd
    have hgd_prod : (g : ℤ) ∣ (2 * c + 1) * (n : ℤ) := dvd_mul_of_dvd_right hgd_n _
    have hgd_k : (g : ℤ) ∣ (2 * c + 1) * (n : ℤ) - 1 := Int.gcd_dvd_right _ _
    have hgd_one : (g : ℤ) ∣ (1 : ℤ) := by
      simpa only [sub_sub_cancel] using Int.dvd_sub hgd_prod hgd_k
    have hgd_one_nat : g ∣ 1 := by exact_mod_cast hgd_one
    exact (Nat.dvd_one.mp hgd_one_nat).symm
  · by_cases hnear : r + 1 = n
    · have hbinom : n.choose r = n :=
        (Nat.choose_symm_of_eq_add hnear.symm).trans (Nat.choose_one_right n)
      simp only [hbinom, hnear, true_and, heq, or_false]
      have hkn : k = (2 * c + 1) * (n : ℤ) - 2 * (c + 1) := by
        have hcast : (r : ℤ) + 1 = (n : ℤ) := by exact_mod_cast hnear
        dsimp [k]
        rw [← hcast]
        ring
      have hdiv : (n : ℤ) ∣ (2 * c + 1) * (n : ℤ) := dvd_mul_of_dvd_right (dvd_refl _) _
      have hgiff : n = g ↔ (n : ℤ) ∣ k := by
        change n = n.gcd k.natAbs ↔ _
        rw [eq_comm, Nat.gcd_eq_left_iff_dvd, Int.natCast_dvd]
      rw [hgiff, hkn]
      exact ⟨fun h => by simpa only [sub_sub_cancel] using Int.dvd_sub hdiv h, Int.dvd_sub hdiv⟩
    · simp only [hnear, heq, false_and, or_self, iff_false]
      by_cases hlt : n < r
      · rw [Nat.choose_eq_zero_of_lt hlt]
        exact ne_of_lt hgpos
      · exact ne_of_gt ((Nat.le_of_dvd hn hgd).trans_lt (lt_choose_of_two_le hr (by omega)))

end Langlands.KazhdanPatterson
