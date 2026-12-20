import Langlands.Endoscopy.Classical.TitsUnitary

/-! # The split central lattice and Levi transport in quasi-split unitary groups -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Unitary

open EvenOrthogonal (Cuts)
open SplitBC (Family size cutLabel cutLabel_monotone cutLabel_isSelfDual)
open QuasiSplitUnitary NormalizedIntertwining
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v
variable {r n : ℕ} {b : Family} {c d : Cuts n}

private theorem positive_iff (x : Lattice r) :
    x ∈ positive .linear r ↔ ∃ i j : Fin r, i < j ∧ axis i - axis j = x := by
  simp [positive, Finset.mem_image]

private theorem descent_apply (x : Lattice r) (i : Fin r) :
    (descent r).act x i = -x i.rev := rfl

private theorem descent_diff (i j : Fin r) :
    (descent r).act (axis i - axis j) = axis j.rev - axis i.rev := by
  funext k
  simp only [descent_apply, Pi.sub_apply, neg_sub, axis, Pi.single_apply]
  simp [Fin.rev_eq_iff]

private theorem standard (b : Family) (c : Cuts n) : (level b c).Standard := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, j, hij, rfl⟩ := (positive_iff x).mp hx
    simp only [sub_dotProduct, axis, single_dotProduct, one_mul, level, sub_nonneg, neg_le_neg_iff]
    exact cutLabel_monotone c hij.le
  · ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, j, hij, rfl⟩ := (positive_iff y).mp hy
      exact (positive_iff _).mpr ⟨j.rev, i.rev, Fin.rev_lt_rev.mpr hij, (descent_diff i j).symm⟩
    · intro hx
      obtain ⟨i, j, hij, rfl⟩ := (positive_iff x).mp hx
      refine ⟨axis j.rev - axis i.rev,
        (positive_iff _).mpr ⟨_, _, Fin.rev_lt_rev.mpr hij, rfl⟩, ?_⟩
      simp only [level, descent_diff, Fin.rev_rev]
  · funext i
    simp only [level, descent_apply, neg_neg]
    exact cutLabel_isSelfDual c i

private theorem orthogonal_iff (x : Lattice (size b n)) :
    (∀ y ∈ (level b c).pos, dotProduct y x = 0) ↔
      ∀ i j, cutLabel b c i = cutLabel b c j → x i = x j := by
  constructor
  · intro h i j hij
    have aux : ∀ k l, k < l → cutLabel b c k = cutLabel b c l → x k = x l := by
      intro k l hkl he
      have hm : axis k - axis l ∈ (level b c).pos :=
        Finset.mem_filter.mpr ⟨(positive_iff _).mpr ⟨_, _, hkl, rfl⟩, by
          simp [sub_dotProduct, axis, level, he]⟩
      simpa [sub_dotProduct, axis, sub_eq_zero] using h _ hm
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact aux i j hlt hij
    · rfl
    · exact (aux j i hgt hij.symm).symm
  · intro h y hy
    obtain ⟨hp, hz⟩ := Finset.mem_filter.mp hy
    obtain ⟨i, j, _, rfl⟩ := (positive_iff y).mp hp
    simp only [sub_dotProduct, axis, single_dotProduct, one_mul, level, sub_eq_zero,
      neg_inj] at hz ⊢
    exact h i j hz

/-- Descent and constancy on each label fiber characterize the split center. -/
theorem splitCenter_iff (x : Lattice (size b n)) :
    x ∈ (level b c).splitCenter ↔ (∀ i, x i.rev = -x i) ∧
      ∀ i j, cutLabel b c i = cutLabel b c j → x i = x j := by
  refine and_congr ?_ (orthogonal_iff x)
  rw [funext_iff]
  exact forall_congr' fun i => by simp only [level, descent_apply, neg_eq_iff_eq_neg]

private theorem perm_apply {a : Signed r} (h : a.valid .linear) (x : Lattice r) (i : Fin r) :
    a.act x (a.perm i) = x i := by simp [Signed.act, h rfl]

/-- A relative permutation respects reversal on the full set of coordinates. -/
theorem relative_rev {a : Signed (size b n)} (h : (level b c).Relative (level b d) a)
    (i : Fin (size b n)) : a.perm i.rev = (a.perm i).rev := by
  let x : Lattice (size b n) := fun j => (j.val : ℤ)
  have e := congrFun (h.2.1 x) (a.perm i)
  simp only [level, perm_apply h.1, descent_apply, neg_inj] at e
  obtain ⟨j, hj⟩ := a.perm.surjective (a.perm i).rev
  rw [← hj, perm_apply h.1] at e
  have : i.rev = j := Fin.ext (Int.ofNat_inj.mp e)
  rw [this, hj]

private theorem perm_dot {a : Signed r} (h : a.valid .linear) (x y : Lattice r) :
    dotProduct (a.act x) (a.act y) = dotProduct x y := by
  unfold dotProduct
  rw [← Equiv.sum_comp a.perm]
  simp only [perm_apply h]

/-- A relative permutation transports the equivalence relation of lying in one block. -/
theorem relative_labels {a : Signed (size b n)} (h : (level b c).Relative (level b d) a)
    (i j : Fin (size b n)) :
    cutLabel b c i = cutLabel b c j ↔ cutLabel b d (a.perm i) = cutLabel b d (a.perm j) := by
  constructor
  · let y := (level b d).level
    have hy : ∀ z ∈ (level b c).pos, dotProduct z (fun k => y (a.perm k)) = 0 := by
      intro z hz
      have hm : a.act z ∈ (level b d).pos := h.2.2 ▸ Finset.mem_image_of_mem a.act hz
      have ey : a.act (fun k => y (a.perm k)) = y := by
        funext l
        obtain ⟨k, rfl⟩ := a.perm.surjective l
        exact perm_apply h.1 _ _
      rw [← perm_dot h.1, ey]
      exact (Finset.mem_filter.mp hm).2
    intro e
    exact neg_injective ((orthogonal_iff _).mp hy i j e)
  · have hx : ∀ z ∈ (level b d).pos, dotProduct z (a.act (level b c).level) = 0 := by
      rw [← h.2.2]
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rw [perm_dot h.1]
      exact (Finset.mem_filter.mp hx).2
    intro e
    have he := (orthogonal_iff _).mp hx _ _ e
    rw [perm_apply h.1, perm_apply h.1] at he
    exact neg_injective he

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]

attribute [local instance] SplitBC.padic_charZero

/-- A permutation respecting reversal has a rational pinned lift. -/
theorem lift_mem (w : Equiv.Perm (Fin (size b n))) (hw : ∀ i, w i.rev = (w i).rev) :
    titsLift E w ∈ points F E b n := by
  rw [points, mem_groupOf_iff_fixed _ (conjugation_sq F E), TwistedGL.glTwist_titsLift]
  congr 1
  ext i
  rw [TwistedGL.thetaWeyl_apply, hw, Fin.rev_rev]

/-- In type A the crossing count gives the pinned general linear lift. -/
theorem matrix_eq_lift {a : Signed r} (ha : a.valid .linear) :
    matrix .linear E.Carrier a = (titsLift E a.perm).val := by
  apply Matrix.ext (m := Fin r) (n := Fin r)
  intro i j
  rw [lift_entry E a.perm i j]
  simp [matrix, row, left, coeff, leading, Coord, Kind.dim, j.isLt, ha rfl, crossings,
    titsExponent, eq_comm (a := i)]

private theorem lift_carries (w : Equiv.Perm (Fin (size b n)))
    (hw : ∀ i, w i.rev = (w i).rev)
    (hl : ∀ i j, cutLabel b c i = cutLabel b c j ↔ cutLabel b d (w i) = cutLabel b d (w j)) :
    Frame.Carries (standardParabolic F E b c) (standardParabolic F E b d)
      ⟨titsLift E w, lift_mem F E w hw⟩ := by
  intro g
  rw [mem_levi, mem_levi]
  have hz (i j : Fin (size b n)) :
      (titsLift E w * g.val * (titsLift E w)⁻¹) (w i) (w j) = 0 ↔ g.val i j = 0 := by
    simp [titsLift_conj_entry, titsDiagonalEntry]
  constructor
  · intro h k l hkl
    obtain ⟨i, rfl⟩ := w.surjective k
    obtain ⟨j, rfl⟩ := w.surjective l
    exact (hz i j).mpr (h i j (mt (hl i j).mp hkl))
  · intro h i j hij
    exact (hz i j).mp (h (w i) (w j) (mt (hl i j).mpr hij))

/-- The pinned lift transports the rational standard Levis. -/
theorem transport (b : Family) (c d : Cuts n) :
    (frame F E b n).Transport (level b c) (level b d) (standardParabolic F E b c)
      (standardParabolic F E b d) := by
  intro a _ h
  have hc := lift_carries F E a.perm (relative_rev h) (relative_labels h)
  refine ⟨⟨titsLift E a.perm, lift_mem F E _ (relative_rev h)⟩, (matrix_eq_lift E h.1).symm,
    ?_, ?_, ⟨fun _ => ⟨h, rfl, by simp [level]⟩, fun _ => hc⟩⟩
  · intro g
    simpa only [frame, inf_top_eq] using hc g
  · simp [frame, outside]

omit [Algebra.IsQuadraticExtension F.Carrier E.Carrier] in
private theorem torus_eq (x : Lattice r) (t : F.Carrierˣ) :
    torus .linear E.Carrier x (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom t) =
      Matrix.diagonal (fun i => algebraMap F.Carrier E.Carrier t.val ^ x i) := by
  have he : ∀ i : Fin r, exponent .linear x i = x i := by
    intro i
    simp [exponent, i.isLt]
  change Matrix.diagonal (fun i : Fin r => algebraMap F.Carrier E.Carrier t.val ^
    exponent .linear x i) = _
  simp only [he]

omit [Algebra.IsQuadraticExtension F.Carrier E.Carrier] in
private theorem powers (x : Lattice r) :
    ∃ g : F.Carrierˣ →* GeneralLinear r E.Carrier, ∀ t,
      (g t).val = Matrix.diagonal (fun i => algebraMap F.Carrier E.Carrier t.val ^ x i) := by
  let f : F.Carrierˣ →* (Fin r → E.Carrier) :=
    { toFun t i := algebraMap F.Carrier E.Carrier t.val ^ x i
      map_one' := by ext i; simp
      map_mul' := by intro s t; ext i; simp [mul_zpow] }
  exact ⟨((Matrix.diagonalRingHom (Fin r) E.Carrier).toMonoidHom.comp f).toHomUnits,
    fun _ => rfl⟩

private theorem powers_mem_iff (x : Lattice (size b n))
    (g : F.Carrierˣ →* GeneralLinear (size b n) E.Carrier)
    (hg : ∀ t, (g t).val = Matrix.diagonal (fun i => algebraMap F.Carrier E.Carrier t.val ^ x i))
    (t : F.Carrierˣ) :
    g t ∈ points F E b n ↔ ∀ i, algebraMap F.Carrier E.Carrier t.val ^ (-x i.rev) =
      algebraMap F.Carrier E.Carrier t.val ^ x i := by
  rw [points, mem_groupOf_iff_fixed _ (conjugation_sq F E), Units.ext_iff, ← Matrix.ext_iff]
  have aux (i j : Fin (size b n)) :
      glTwist (conjugation F E) _ (conjugation_sq F E) (g t) i j = g t i j ↔
        (if i = j then algebraMap F.Carrier E.Carrier t.val ^ (-x i.rev) else 0) =
        (if i = j then algebraMap F.Carrier E.Carrier t.val ^ x i else 0) := by
    rw [glTwist_entry, ← map_inv, hg, hg]
    by_cases h : i = j
    · subst j
      simp [← mul_pow, map_zpow₀, zpow_neg]
    · simp [h, Ne.symm h]
  simp_rw [aux]
  constructor
  · intro h i
    simpa using h i i
  · intro h i j
    rw [h]

private theorem faithful (b : Family) (n : ℕ) : (frame F E b n).Faithful :=
  ⟨fun _ _ h => Subtype.ext (Units.ext h), rfl, fun _ _ => rfl⟩

private theorem realizes (b : Family) (c : Cuts n) :
    (frame F E b n).Realizes (level b c) (standardParabolic F E b c) F.Carrier := by
  refine ⟨faithful F E b n, standard b c, ?_⟩
  intro x
  obtain ⟨hr, hl⟩ := (splitCenter_iff x.val).mp x.property
  obtain ⟨g, hg⟩ := powers F E x.val
  have hu (t) : g t ∈ points F E b n := by
    rw [powers_mem_iff F E x.val g hg]
    intro i
    rw [hr, neg_neg]
  let u := g.codRestrict (points F E b n) hu
  have hm (t) : u t ∈ (standardParabolic F E b c).M := by
    rw [mem_levi]
    intro i j hij
    change (g t).val i j = 0
    rw [hg, Matrix.diagonal_apply_ne _ (fun h => hij (congrArg (cutLabel b c) h))]
  let f := u.codRestrict (standardParabolic F E b c).M hm
  have hcomm (t) (m : (standardParabolic F E b c).M) : Commute (f t) m := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    change (g t).val * m.val.val.val = m.val.val.val * (g t).val
    rw [hg]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : cutLabel b c i = cutLabel b c j
    · rw [hl i j h, mul_comm]
    · rw [(mem_levi F E b c m.val).mp m.property i j h, mul_zero, zero_mul]
  refine ⟨f, ?_, fun t => ⟨Subgroup.mem_top _, fun m _ => hcomm t m⟩,
    Subgroup.mem_center_iff.mpr fun m => (hcomm _ m).symm⟩
  intro t
  rw [torus_eq]
  exact hg t

private theorem two_injective : Function.Injective (fun k : ℤ => (2 : E.Carrier) ^ k) := by
  intro i j hij
  apply zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num)
  apply Rat.cast_injective (α := E.Carrier)
  simpa only [Rat.cast_zpow, Rat.cast_ofNat] using hij

/-- Invariance under rational permutations of the blocks forces block constancy
for a lattice element satisfying descent. -/
private theorem constant_on_blocks (x : Lattice (size b n)) (hr : ∀ i, x i.rev = -x i)
    (hinv : ∀ w : Equiv.Perm (Fin (size b n)), (∀ k, w k.rev = (w k).rev) →
      (∀ k, cutLabel b c (w k) = cutLabel b c k) → ∀ i, x (w i) = x i) :
    ∀ i j, cutLabel b c i = cutLabel b c j → x i = x j := by
  have hzero (k) (hk : cutLabel b c k = 0) : x k = 0 := by
    have he : cutLabel b c k = cutLabel b c k.rev := by
      rw [cutLabel_isSelfDual c k, hk, neg_zero]
    have hw (l) : Equiv.swap k k.rev l.rev = (Equiv.swap k k.rev l).rev := by
      rw [Fin.rev_injective.map_swap, Fin.rev_rev, Equiv.swap_comm k k.rev]
    have h := hinv _ hw (Equiv.apply_swap_eq_self he) k
    rw [Equiv.swap_apply_left, hr] at h
    omega
  intro i j hij
  by_cases hz : cutLabel b c i = 0
  · rw [hzero i hz, hzero j (hij.symm.trans hz)]
  by_cases he : i = j
  · rw [he]
  have hrev : cutLabel b c i.rev = cutLabel b c j.rev := by
    rw [cutLabel_isSelfDual c i, cutLabel_isSelfDual c j, hij]
  have hne (k l) (hk : cutLabel b c k = cutLabel b c i) (hl : cutLabel b c l = cutLabel b c i) :
      k ≠ l.rev := by
    intro h
    rw [h, cutLabel_isSelfDual c l, hl] at hk
    omega
  have hdis : (Equiv.swap i j).Disjoint (Equiv.swap i.rev j.rev) := by
    apply Equiv.Perm.disjoint_swap_swap
    simp [he, hne i i rfl rfl, hne i j rfl hij.symm, hne j i hij.symm rfl,
      hne j j hij.symm hij.symm, Fin.rev_injective.ne he]
  let w := Equiv.swap i j * Equiv.swap i.rev j.rev
  have hw (k) : w k.rev = (w k).rev := by
    simp only [w, Equiv.Perm.mul_apply, Fin.rev_injective.map_swap, Fin.rev_rev]
    exact DFunLike.congr_fun hdis.commute.eq k.rev
  have hl (k) : cutLabel b c (w k) = cutLabel b c k := by
    rw [show w k = Equiv.swap i j (Equiv.swap i.rev j.rev k) from rfl,
      Equiv.apply_swap_eq_self hij, Equiv.apply_swap_eq_self hrev]
  have h := hinv w hw hl i
  rw [show w i = j by simp [w, Equiv.swap_apply_of_ne_of_ne (hne i i rfl rfl)
    (hne i j rfl hij.symm)]] at h
  exact h.symm

private theorem exhausts (b : Family) (c : Cuts n) :
    (frame F E b n).Exhausts (level b c) (standardParabolic F E b c) F.Carrier := by
  rintro x ⟨f, hf⟩
  let D := standardParabolic F E b c
  let g := (points F E b n).subtype.comp (D.M.subtype.comp f)
  have hg (t) : (g t).val = Matrix.diagonal (fun i => algebraMap F.Carrier E.Carrier t.val ^ x i) :=
    (hf.1 t).trans (torus_eq F E x t)
  let t : F.Carrierˣ := Units.mk0 2 (by norm_num)
  have ht : algebraMap F.Carrier E.Carrier t.val = 2 := by simp [t, map_ofNat]
  have hr (i) : x i.rev = -x i := by
    have h := (powers_mem_iff F E x g hg t).mp (f t).val.property i
    rw [ht] at h
    exact neg_eq_iff_eq_neg.mp (two_injective E h)
  refine (splitCenter_iff x).mpr ⟨hr, constant_on_blocks x hr ?_⟩
  intro w hw hl i
  let u : points F E b n := ⟨titsLift E w, lift_mem F E w hw⟩
  have hu : u ∈ D.M := by
    rw [show D = standardParabolic F E b c from rfl, mem_levi]
    intro j k hjk
    change titsLift E w j k = 0
    rw [lift_entry, ite_eq_right (show j ≠ w k from fun e => hjk (e ▸ hl k))]
  have hc := hf.2.1 t |>.2 ⟨u, hu⟩ (Subgroup.mem_top _)
  have eq : ((g t).val * (titsLift E w).val) (w i) i =
      ((titsLift E w).val * (g t).val) (w i) i :=
    congrArg (fun m : D.M => m.val.val.val (w i) i) hc.eq
  rw [hg, ht, Matrix.diagonal_mul, Matrix.mul_diagonal, lift_entry, ite_eq_left rfl, mul_comm] at eq
  exact two_injective E (mul_left_cancel₀ (by simp) eq)

/-- Rational split center and based Levi transport in both unitary parities. -/
theorem geometry : GeometryStatement.{u,v} := by
  intro p _ F E _ _ b n c
  exact ⟨realizes F E b c, exhausts F E b c, transport F E b c⟩

end Langlands.Endoscopy.ClassicalTits.Unitary
