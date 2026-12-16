import Langlands.Endoscopy.Real.RealEllipticWeylStatement
import Langlands.Endoscopy.Real.RealEllipticStableProof

/-! # Fixed Weyl representatives in signed elliptic charts -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes

namespace EllipticPlanes

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m} {e : Chart d s}

private theorem flip_product (w : SignedOrder m) :
    (∏ i, if w.flip i then (-1 : ℂ) else 1) = 1 := by
  rw [Fintype.prod_option]
  have h : (∏ i, if w.flip (some i) then (-1 : ℂ) else 1) =
      (-1 : ℂ) ^ (Finset.univ.filter (fun i => w.2 i)).card := by
    rw [← Finset.prod_const, Finset.prod_filter]
    rfl
  rw [h, neg_one_pow_eq_ite, SignedOrder.flip]
  by_cases ho : Odd (Finset.univ.filter (fun i => w.2 i)).card
  · simp [ho, Nat.not_even_iff_odd.mpr ho]
  · simp [ho, Nat.not_odd_iff_even.mp ho]

/-- The sums and differences give two copies of the same permutation.
Only the differences contribute signs. -/
private theorem det_reorder (w : SignedOrder m) : LinearEquiv.det w.reorder = 1 := by
  let C : Pairs m ≃ₗ[ℂ] Space m ℂ :=
    { toFun := fun x => Sum.elim (fun i => (x i).1 + (x i).2) (fun i => (x i).1 - (x i).2)
      invFun := fun y i => ((y (.inl i) + y (.inr i)) / 2, (y (.inl i) - y (.inr i)) / 2)
      left_inv := by intro x; funext i; apply Prod.ext <;> dsimp <;> ring
      right_inv := by intro y; funext i; cases i <;> dsimp <;> ring
      map_add' := by intro x y; funext i; cases i <;> simp <;> ring
      map_smul' := by intro a x; funext i; cases i <;> simp <;> ring }
  let P := Equiv.Perm.sumCongr w.index w.index
  let D : Index m → ℂ := Sum.elim (fun _ => 1) (fun i => if w.flip i then -1 else 1)
  have hP : P.sign = 1 := by rw [Equiv.Perm.sign_sumCongr, Int.units_mul_self]
  have hD : ∏ i, D i = 1 := by
    rw [Fintype.prod_sum_type]
    change (∏ _ : Half m, (1 : ℂ)) * _ = 1
    rw [Finset.prod_const_one, one_mul]
    exact flip_product w
  have h (x : Pairs m) (i : Index m) : C (w.reorder x) (P i) = D i * C x i := by
    cases i with
    | inl i =>
      change (w.reorder x (w.index i)).1 + (w.reorder x (w.index i)).2 =
        1 * ((x i).1 + (x i).2)
      rw [w.reorder_apply]
      cases w.flip i <;> simp [SignedOrder.exchange, add_comm]
    | inr i =>
      change (w.reorder x (w.index i)).1 - (w.reorder x (w.index i)).2 =
        (if w.flip i then -1 else 1) * ((x i).1 - (x i).2)
      rw [w.reorder_apply]
      cases w.flip i <;> simp [SignedOrder.exchange]
  let A := (C.symm.trans w.reorder).trans C
  have hm : (LinearMap.toMatrix' A.toLinearMap).submatrix P id = Matrix.diagonal D := by
    ext i j
    rw [Matrix.submatrix_apply, LinearMap.toMatrix'_apply]
    change C (w.reorder (C.symm (Pi.single j 1))) (P i) = _
    rw [h, C.apply_symm_apply]
    by_cases he : i = j <;> simp [he]
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_permute, hP, Matrix.det_diagonal, hD, LinearMap.det_toMatrix'] at hd
  rw [← LinearEquiv.det_conj w.reorder C]
  apply Units.ext
  rw [LinearEquiv.coe_det, Units.val_one]
  simpa using hd

namespace ComplexChart

variable (E : ComplexChart e)

theorem lift_special (w : SignedOrder m) : E.lift w ∈ special m (complexUnit d) := by
  change LinearEquiv.det (E.coord.trans (w.reorder.trans E.coord.symm)) = 1
  exact (LinearEquiv.det_conj w.reorder E.coord.symm).trans (det_reorder w)

variable {n : full m (complexUnit d)}

/-- The rotation in the fixed class equation disappears from the action on the torus. -/
private theorem fixed_pullback (hn : E.FixedClass n) :
    ∃ φ : Points m → Points m, Function.Injective φ ∧
      (∀ a, n * E.rotate (φ a) = E.rotate a * n) ∧
      ∀ a, φ (theta m a) = theta m (φ a) := by
  obtain ⟨hnorm, b, hb⟩ := hn
  have hex (a : Points m) : ∃ c, n * E.rotate c = E.rotate a * n := by
    obtain ⟨c, hc⟩ := (Subgroup.mem_normalizer_iff''.mp hnorm (E.rotate a)).mp ⟨a, rfl⟩
    exact ⟨c, by rw [hc, ← mul_assoc, mul_inv_cancel_left]⟩
  choose φ hφ using hex
  refine ⟨φ, ?_, hφ, ?_⟩
  · intro a c h
    apply E.rotate_injective
    apply mul_right_cancel (b := n)
    rw [← hφ, ← hφ, h]
  · intro a
    have ht (c : Points m) : E.twisted b * E.rotate c = E.rotate (theta m c) * E.twisted b := by
      rw [twisted, mul_assoc, mirror_rotate, ← mul_assoc, ← mul_assoc,
        ← map_mul, ← map_mul, mul_comm b]
    apply E.rotate_injective
    apply mul_left_cancel (a := n)
    apply mul_right_cancel (b := E.twisted b)
    rw [hφ, mul_assoc, ← hb, ← mul_assoc, ← mirror_rotate, mul_assoc, ← hφ,
      ← mul_assoc, hb, mul_assoc, ht, ← mul_assoc]

/-- Any nonzero coordinate in the image of the first axis determines its entire weight. -/
private theorem pullback_axis {φ : Points m → Points m}
    (hφ : ∀ a, n * E.rotate (φ a) = E.rotate a * n) (i : Half m) :
    ∃ (j : Half m) (c : Bool), ∀ a, φ a i = SignedOrder.oriented (a j) c := by
  let x := E.coord.symm (Pi.single i (1, 0))
  have hx : E.coord x = Pi.single i (1, 0) := E.coord.apply_symm_apply _
  have hx0 : x ≠ 0 := by
    intro hz
    have h := congrFun hx i
    simpa [hz] using congrArg Prod.fst h
  have hv (b : Points m) : (E.rotate b).val x = (b i).val • x := by
    apply E.coord.injective
    rw [E.rotate_apply, map_smul, hx]
    funext j
    by_cases h : j = i <;> simp [h, scale, pairScale]
  let y := E.coord (n.val x)
  have hy : ∃ j, y j ≠ 0 := by
    by_contra! h
    exact hx0 (n.val.map_eq_zero_iff.mp (E.coord.map_eq_zero_iff.mp (funext h)))
  obtain ⟨j, hj⟩ := hy
  have he (a : Points m) : (φ a i).val • y j = pairScale (a j) (y j) := by
    have h : n.val ((E.rotate (φ a)).val x) = (E.rotate a).val (n.val x) :=
      congrArg (fun k : full m (complexUnit d) => k.val x) (hφ a)
    rw [hv, map_smul] at h
    have h' := congrArg E.coord h
    rw [map_smul, E.rotate_apply] at h'
    exact congrFun h' j
  by_cases h : (y j).1 = 0
  · have h' : (y j).2 ≠ 0 := fun hz => hj (Prod.ext h hz)
    exact ⟨j, true, fun a => Units.ext (mul_right_cancel₀ h' (congrArg Prod.snd (he a)))⟩
  · exact ⟨j, false, fun a => Units.ext (mul_right_cancel₀ h (congrArg Prod.fst (he a)))⟩

end ComplexChart

private theorem separating_unit : ∃ z : ℂˣ, z ≠ 1 ∧ z ≠ z⁻¹ := by
  refine ⟨Units.mk0 2 (by norm_num), ?_, ?_⟩ <;> intro he <;>
    have h := congrArg Units.val he <;> norm_num at h

namespace SignedOrder

/-- The action of a signed order on complex torus points determines it. -/
theorem pull_injective : Function.Injective (pull (m := m)) := by
  intro v w he
  obtain ⟨z, hz, hi⟩ := separating_unit
  have h (i : Fin m) (a : Points m) :
      oriented (a (some (v.1 i))) (v.2 i) = oriented (a (some (w.1 i))) (w.2 i) :=
    congrArg (fun f : MulAut (Points m) => f a (some i)) he
  apply Prod.ext
  · apply Equiv.ext
    intro i
    by_contra hne
    have ha := h i (fun j => if j = some (v.1 i) then z else 1)
    cases hv : v.2 i <;> simp [oriented, hv, Ne.symm hne, hz] at ha
  · funext i
    have ha := h i (fun _ => z)
    cases hv : v.2 i <;> cases hw : w.2 i <;>
      first | rfl | simp [oriented, hv, hw, hi, hi.symm] at ha

end SignedOrder

/-- A signed permutation commuting with the last exchange is determined on the
first pairs, leaving just the choice of orientation of the last pair. -/
private theorem pullback_order {φ : Points m → Points m} (hinj : Function.Injective φ)
    (ht : ∀ a, φ (theta m a) = theta m (φ a)) (p : Half m → Half m) (c : Half m → Bool)
    (hp : ∀ i a, φ a i = SignedOrder.oriented (a (p i)) (c i)) :
    ∃ w : SignedOrder m, (∀ a, φ a = w.pull a) ∨ (∀ a, φ a = w.pull (theta m a)) := by
  obtain ⟨z, hz, hi⟩ := separating_unit
  have hsurj : Function.Surjective p := by
    intro j
    by_contra! h
    let a : Points m := fun i => if i = j then z else 1
    have ha : a = 1 := hinj (by funext i; rw [hp, hp]; simp [a, h i])
    exact hz (by simpa [a] using congrFun ha j)
  have hlast : p none = none := by
    cases he : p none with
    | none => rfl
    | some j =>
      let a : Points m := fun _ => z
      have h : φ (theta m a) none = (φ a none)⁻¹ := congrFun (ht a) none
      rw [hp, hp, he] at h
      change SignedOrder.oriented z (c none) = (SignedOrder.oriented z (c none))⁻¹ at h
      cases hc : c none <;> simp [hc, SignedOrder.oriented, hi, hi.symm] at h
  let P := Equiv.ofBijective p (Finite.surjective_iff_bijective.mp hsurj)
  let w : SignedOrder m := (P.removeNone, fun i => c (some i))
  have hfirst (i : Fin m) : some (w.1 i) = p (some i) := by
    apply P.removeNone_some
    cases he : P (some i) with
    | none => exact absurd (P.injective (he.trans hlast.symm)) (by simp)
    | some j => exact ⟨j, rfl⟩
  refine ⟨w, ?_⟩
  by_cases h : c none = w.flip none
  · left
    intro a
    funext i
    rw [hp]
    cases i with
    | none => rw [hlast, h]; rfl
    | some i => rw [← hfirst i]; rfl
  · right
    intro a
    funext i
    rw [hp]
    cases i with
    | none =>
      rw [hlast, Bool.eq_not_of_ne h]
      change _ = SignedOrder.oriented (a none)⁻¹ (w.flip none)
      cases w.flip none <;> simp [SignedOrder.oriented]
    | some i => rw [← hfirst i]; rfl

namespace ComplexChart

variable (E : ComplexChart e) {n g : full m (complexUnit d)}

/-- Two representatives inducing the same pullback differ by a rotation. -/
private theorem same_pullback {φ : Points m → Points m}
    (hn : ∀ a, n * E.rotate (φ a) = E.rotate a * n)
    (hg : ∀ a, g * E.rotate (φ a) = E.rotate a * g) :
    ∃ b, n = g * E.rotate b := by
  have h : E.Intertwines E (n * g⁻¹) := by
    intro a
    apply mul_right_cancel (b := g)
    rw [mul_assoc, ← hg, ← mul_assoc, inv_mul_cancel_right,
      mul_assoc (E.rotate a), inv_mul_cancel_right, hn]
  obtain ⟨a, ha, _⟩ := realEllipticStable m d s s e e E E _ h
  have hself : E.transition E = 1 := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact E.coord.injective (E.transition_apply E x)
  rw [hself, one_mul, mul_inv_eq_iff_eq_mul] at ha
  exact ⟨φ a, ha.trans (hg a).symm⟩

private theorem fixed_factor (hn : E.FixedClass n) (hs : n ∈ special m (complexUnit d)) :
    ∃ w : SignedOrder m, ∃ a, n = E.lift w * E.rotate a := by
  obtain ⟨φ, hinj, hφ, ht⟩ := E.fixed_pullback hn
  choose p c hp using E.pullback_axis hφ
  obtain ⟨w, hw | hw⟩ := pullback_order hinj ht p c hp
  · exact ⟨w, E.same_pullback hφ (g := E.lift w) (fun a => by rw [hw, lift_rotate])⟩
  · have hg (a : Points m) :
        E.mirror * E.lift w * E.rotate (φ a) = E.rotate a * (E.mirror * E.lift w) := by
      have h : theta m (theta m a) = a := by
        funext i
        cases i <;> simp [theta, ellipticReflection]
      rw [hw, mul_assoc, lift_rotate, ← mul_assoc, mirror_rotate, h, mul_assoc]
    obtain ⟨b, hb⟩ := E.same_pullback hφ hg
    change det m (complexUnit d) n = 1 at hs
    rw [hb, map_mul, map_mul, E.det_mirror,
      show det m _ (E.lift w) = 1 from E.lift_special w,
      show det m _ (E.rotate b) = 1 from E.rotate_special b, mul_one, mul_one] at hs
    have h := congrArg Units.val hs
    norm_num at h

private theorem factor_pullback {w : SignedOrder m} (h : ∃ b, n = E.lift w * E.rotate b)
    (a : Points m) : n * E.rotate (w.pull a) = E.rotate a * n := by
  obtain ⟨b, rfl⟩ := h
  rw [mul_assoc, ← map_mul, mul_comm b, map_mul, ← mul_assoc, lift_rotate, mul_assoc]

end ComplexChart

end EllipticPlanes

theorem realEllipticWeyl : RealEllipticWeylStatement := by
  intro m d s e E
  refine ⟨E.lift_special, ?_⟩
  intro n hn
  obtain ⟨w, hw⟩ := E.fixed_factor hn n.property
  refine ⟨w, hw, ?_⟩
  intro v hv
  apply SignedOrder.pull_injective
  apply MulEquiv.ext
  intro a
  apply E.rotate_injective
  apply mul_left_cancel (a := n.val)
  rw [E.factor_pullback hv, E.factor_pullback hw]

end Langlands.Endoscopy.Real
