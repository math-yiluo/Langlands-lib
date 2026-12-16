import Langlands.Endoscopy.Real.RealEllipticRegularStatement

/-! # Abelian centralizers in signed elliptic charts -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes

namespace EllipticPlanes.ComplexChart

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m} {e : Chart d s} {E : ComplexChart e}
    {a : Points m}

/-- In the eigenbasis, a commuting special isometry has diagonal matrix of determinant one
as soon as the eigenvalues separate the axes. -/
private theorem diagonal_action (ha : Function.Injective (eigenvalues a))
    (g : special m (complexUnit d)) (hg : Commute g.val (E.twisted a)) :
    ∃ c : Index m → ℂ, (∏ i, c i) = 1 ∧ ∀ (x : Space m ℂ) (i : Index m),
      eigenBasis a (E.coord (g.val.val x)) i = c i * eigenBasis a (E.coord x) i := by
  let A := E.coord.trans (eigenBasis a)
  let F := A.toLinearMap ∘ₗ g.val.val.toLinearMap ∘ₗ A.symm.toLinearMap
  let c := fun i => F (Pi.single i 1) i
  have hF : LinearMap.toMatrix' F = Matrix.diagonal c := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      exact (ite_eq_left rfl).symm
    rw [ite_eq_right hij]
    let x := A.symm (Pi.single j 1)
    have hx : A x = Pi.single j 1 := A.apply_symm_apply _
    have hv : (E.twisted a).val x = eigenvalues a j • x := by
      apply A.injective
      rw [map_smul, hx]
      funext k
      change eigenBasis a (E.coord ((E.twisted a).val x)) k = _
      rw [E.twisted_eigenvalues, show eigenBasis a (E.coord x) = _ from hx]
      by_cases h : k = j <;> simp [h]
    have he : g.val.val ((E.twisted a).val x) = (E.twisted a).val (g.val.val x) :=
      congrArg (fun z : full m (complexUnit d) => z.val x) hg.eq
    rw [hv, map_smul] at he
    have h := congrArg (fun z => A z i) he
    simp only [map_smul, Pi.smul_apply, smul_eq_mul] at h
    exact (mul_eq_mul_right_iff.mp (h.trans (E.twisted_eigenvalues a _ i))).resolve_left
      (fun hji => hij (ha hji.symm))
  refine ⟨c, ?_, ?_⟩
  · rw [← Matrix.det_diagonal, ← hF, LinearMap.det_toMatrix']
    exact (LinearMap.det_conj g.val.val.toLinearMap A).trans
      ((LinearEquiv.coe_det g.val.val).symm.trans
        (congrArg Units.val (show det m _ g.val = 1 from g.property)))
  · intro x i
    have h := Matrix.mulVec_diagonal c (A x) i
    rw [← hF, LinearMap.toMatrix'_mulVec] at h
    change A (g.val.val (A.symm (A x))) i = _ at h
    rwa [A.symm_apply_apply] at h

/-- Restrict the cross form to each initial plane and the positive eigenline of the
last plane. The determinant then recovers the multiplier of the negative eigenline. -/
private theorem diagonal_constraints {c : Index m → ℂ} (hd : (∏ i, c i) = 1)
    (hi : ∀ x : Space m ℂ,
      cross ((eigenBasis a).symm (fun i => c i * x i)) ((eigenBasis a).symm (fun i => c i * x i)) =
      cross ((eigenBasis a).symm x) ((eigenBasis a).symm x)) :
    (∀ i : Half m, c (.inl i) * c (.inr i) = 1) ∧ c (.inl none) = c (.inr none) := by
  have hp (j : Fin m) : c (.inl (some j)) * c (.inr (some j)) = 1 := by
    let v : Half m → ℂ := Pi.single (some j) 1
    have h := hi (Sum.elim v v)
    simp [cross, Fintype.sum_option, eigenBasis, v, Pi.single_apply, mul_ite, ite_mul,
      Finset.sum_add_distrib] at h
    linear_combination h / 2
  have hlast : c (.inl none) * c (.inr none) = 1 := by
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib, Fintype.prod_option] at hd
    simpa only [hp, Finset.prod_const_one, mul_one] using hd
  have hs : c (.inl none) * c (.inl none) = 1 := by
    have h := hi (Pi.single (.inl none) 1)
    simp [cross, Fintype.sum_option, eigenBasis, Pi.single_apply] at h
    apply mul_left_cancel₀ (inv_ne_zero (a none).ne_zero)
    linear_combination 2 * h
  refine ⟨?_, mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hlast) (hs.trans hlast.symm)⟩
  rintro (_ | j)
  · exact hlast
  · exact hp j

private theorem fixed_of_simple (ha : Function.Injective (eigenvalues a)) :
    E.HasFixedCentralizer a := by
  intro g
  constructor
  · intro hg
    obtain ⟨c, hd, hc⟩ := diagonal_action ha g hg
    have hi (x : Space m ℂ) :
        cross ((eigenBasis a).symm (fun i => c i * x i)) ((eigenBasis a).symm (fun i => c i * x i)) =
        cross ((eigenBasis a).symm x) ((eigenBasis a).symm x) := by
      let y := E.coord.symm ((eigenBasis a).symm x)
      have hy : E.coord y = (eigenBasis a).symm x := E.coord.apply_symm_apply _
      have h : E.coord (g.val.val y) = (eigenBasis a).symm (fun i => c i * x i) := by
        apply (eigenBasis a).injective
        rw [LinearEquiv.apply_symm_apply]
        funext i
        rw [hc, hy, LinearEquiv.apply_symm_apply]
      rw [← h, ← hy, E.isometry, E.isometry]
      exact g.val.property y y
    obtain ⟨hp, hl⟩ := diagonal_constraints hd hi
    let b : Points m := fun i => Units.mkOfMulEqOne _ _ (hp i)
    have hb : E.rotate b = g.val := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      apply E.coord.injective
      rw [E.rotate_apply]
      apply (eigenBasis a).injective
      funext i
      rw [hc]
      rcases i with (_ | j) | (_ | j)
      · change c (.inl none) * (E.coord x none).1 + (a none).val *
          (c (.inr none) * (E.coord x none).2) = c (.inl none) *
          ((E.coord x none).1 + (a none).val * (E.coord x none).2)
        rw [hl]
        ring
      · rfl
      · change c (.inl none) * (E.coord x none).1 - (a none).val *
          (c (.inr none) * (E.coord x none).2) = c (.inr none) *
          ((E.coord x none).1 - (a none).val * (E.coord x none).2)
        rw [hl]
        ring
      · rfl
    exact ⟨b, (E.rotate_commute a b).mp (hb.symm ▸ hg), hb⟩
  · rintro ⟨b, h, hb⟩
    rw [← hb]
    exact (E.rotate_commute a b).mpr h

/-- A signed permutation fixing the final plane setwise commutes with the mirror.
It commutes with a rotation precisely when it preserves the rotation parameters. -/
private theorem signed_permutation (E : ComplexChart e) (p : Equiv.Perm (Half m))
    (hp : p none = none) (flip : Half m → Bool) :
    ∃ k : full m (complexUnit d), Commute k E.mirror ∧
      ∀ b : Points m, Commute k (E.rotate b) ↔
        ∀ i, b i = if flip i then (b (p i))⁻¹ else b (p i) := by
  let f : Pairs m →ₗ[ℂ] Pairs m :=
    { toFun := fun x i => if flip i then (x (p i)).swap else x (p i)
      map_add' := by intro x y; funext i; cases h : flip i <;> simp [h]
      map_smul' := by intro c x; funext i; cases h : flip i <;> simp [h] }
  have hf : Function.Injective f := by
    intro x y h
    funext j
    obtain ⟨i, rfl⟩ := p.surjective j
    cases he : flip i <;> simpa [f, he] using congrFun h i
  have hiso (x y : Pairs m) : cross (f x) (f y) = cross x y := by
    apply Fintype.sum_equiv p
    intro i
    cases h : flip i <;> simp [f, h, add_comm]
  let F := LinearEquiv.ofBijective f ⟨hf, LinearMap.injective_iff_surjective.mp hf⟩
  let k : full m (complexUnit d) :=
    ⟨E.coord.trans (F.trans E.coord.symm), by
      intro x y
      change EvenOrthogonal.pairing _ _ (E.coord.symm (f (E.coord x)))
        (E.coord.symm (f (E.coord y))) = EvenOrthogonal.pairing _ _ x y
      rw [← E.isometry, E.coord.apply_symm_apply, E.coord.apply_symm_apply, hiso, E.isometry]⟩
  have hk (x : Space m ℂ) : E.coord (k.val x) = f (E.coord x) := E.coord.apply_symm_apply _
  refine ⟨k, ?_, ?_⟩
  · change k * E.mirror = E.mirror * k
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply E.coord.injective
    change E.coord (k.val (E.mirror.val x)) = E.coord (E.mirror.val (k.val x))
    rw [hk, E.mirror_apply, E.mirror_apply, hk]
    funext i
    cases i with
    | none => cases he : flip none <;> simp [f, lastSwap, hp, he]
    | some i =>
      obtain ⟨j, hj⟩ : ∃ j, p (some i) = some j := Option.ne_none_iff_exists'.mp
        (by rw [← hp, p.injective.ne_iff]; simp)
      cases he : flip (some i) <;> simp [f, lastSwap, he, hj]
  · intro b
    constructor
    · intro h i
      let x := E.coord.symm (fun _ => (1, 1))
      have hx : E.coord x = fun _ => (1, 1) := E.coord.apply_symm_apply _
      have he : E.coord (k.val ((E.rotate b).val x)) = E.coord ((E.rotate b).val (k.val x)) :=
        congrArg (fun z : full m (complexUnit d) => E.coord (z.val x)) h.eq
      rw [hk, E.rotate_apply, E.rotate_apply, hk, hx] at he
      apply Units.ext
      cases hh : flip i <;>
        simpa [f, hh, scale, pairScale] using congrArg Prod.fst (congrFun he.symm i)
    · intro h
      change k * E.rotate b = E.rotate b * k
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      apply E.coord.injective
      change E.coord (k.val ((E.rotate b).val x)) = E.coord ((E.rotate b).val (k.val x))
      rw [hk, E.rotate_apply, E.rotate_apply, hk]
      funext i
      cases hh : flip i <;> simp [f, hh, scale, pairScale, h i]

/-- Multiplication by the twist corrects a negative determinant without affecting
commutation with a fixed rotation. -/
private theorem commute_of_abelian (ha : E.AbelianFixed a) {k : full m (complexUnit d)}
    (hk : Commute k (E.twisted a)) {b : Points m} (hb : theta m b = b) :
    Commute k (E.rotate b) := by
  have hr := (E.rotate_commute a b).mpr hb
  have h (l : full m (complexUnit d)) (hd : det m _ l = 1) (hl : Commute l (E.twisted a)) :
      Commute l (E.rotate b) :=
    congrArg Subtype.val (ha ⟨l, hd⟩ ⟨_, E.rotate_special b⟩ hl hr).eq
  rcases det_eq_one_or_neg_one k with hd | hd
  · exact h k (Units.ext hd) hk
  · have hd' : det m _ (k * E.twisted a) = 1 := by
      rw [map_mul, E.det_twisted, show det m _ k = -1 from Units.ext hd, neg_one_mul, neg_neg]
    have he := (h _ hd' (hk.mul_left (Commute.refl _))).eq
    rw [mul_assoc, ← hr.eq, ← mul_assoc, ← mul_assoc] at he
    exact mul_right_cancel he

/-- A coincidence up to inversion yields a signed transposition. A fixed rotation
supported on one plane detects both displacement and reversal of its two axes. -/
private theorem separate (ha : E.AbelianFixed a) (i j : Fin m) (r : Bool)
    (he : a (some i) = if r then (a (some j))⁻¹ else a (some j)) :
    i = j ∧ r = false := by
  let p := Equiv.swap (some i) (some j)
  let flip := fun k : Half m => if k = some i ∨ k = some j then r else false
  obtain ⟨k, hm, hk⟩ := signed_permutation E p (by simp [p, Equiv.swap_apply_def]) flip
  have hka : Commute k (E.rotate a) := by
    apply (hk a).mpr
    intro l
    by_cases hi : l = some i
    · subst l
      simpa [flip, p] using he
    by_cases hj : l = some j
    · subst l
      simp only [flip, p, Equiv.swap_apply_right, or_true, ite_true]
      rw [he]
      cases r <;> simp
    simp [flip, hi, hj, p, Equiv.swap_apply_of_ne_of_ne hi hj]
  let z : ℂˣ := Units.mk0 2 (by norm_num)
  let b : Points m := fun l => if l = some i then z else 1
  have hb : theta m b = b := (theta_fixed b).mpr (Or.inl (by simp [b]))
  have h := congrArg Units.val ((hk b).mp (commute_of_abelian ha (hka.mul_right hm) hb) (some i))
  by_cases hij : i = j
  · subst j
    refine ⟨rfl, ?_⟩
    cases r
    · rfl
    · norm_num [p, flip, b, z] at h
  · cases r <;> norm_num [p, flip, b, z, Ne.symm hij] at h

private theorem simple_of_abelian (ha : E.AbelianFixed a) :
    Function.Injective (eigenvalues a) := by
  have he {i j : Fin m} (h : (a (some i)).val = (a (some j)).val) : i = j :=
    (separate ha i j false (Units.ext h)).1
  have hn (i j : Fin m) : (a (some i)).val ≠ (a (some j)).val⁻¹ := by
    intro h
    have eq : a (some i) = (a (some j))⁻¹ := Units.ext (by simpa using h)
    exact Bool.noConfusion (separate ha i j true eq).2
  have hp (i : Fin m) : (a (some i)).val ≠ 1 := fun h => hn i i (by simp [h])
  have hm (i : Fin m) : (a (some i)).val ≠ -1 := fun h => hn i i (by simp [h])
  have hmi (i : Fin m) : (a (some i)).val⁻¹ ≠ -1 := fun h =>
    hm i (by simpa using congrArg Inv.inv h)
  have hsign : (1 : ℂ) ≠ -1 := by norm_num
  intro i j h
  rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
    simp [eigenvalues, hn, hp, hm, hmi, hsign, Ne.symm hsign] at h ⊢
  all_goals first | exact he h | exact (hp _ h.symm).elim | exact (hm _ h.symm).elim |
    exact (hmi _ h.symm).elim | exact (hn _ _ h.symm).elim

end EllipticPlanes.ComplexChart

/-- Simple spectrum describes the special centralizer and is forced by its abelianness. -/
theorem realEllipticRegular : RealEllipticRegularStatement := by
  intro m d s e E a
  exact ⟨ComplexChart.fixed_of_simple, ComplexChart.simple_of_abelian⟩

end Langlands.Endoscopy.Real
