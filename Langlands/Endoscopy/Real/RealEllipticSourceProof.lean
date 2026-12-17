import Langlands.Endoscopy.Real.RealEllipticSourceStatement
import Langlands.Endoscopy.Real.RealEllipticComponentProof

/-! # The centralizer of a normalized odd real Weil parameter -/

noncomputable section

namespace Langlands.Endoscopy.Real

open Weil.Archimedean RealWeil EllipticInvolution EllipticComponent EllipticBlockWeil
  Langlands.QuadraticForm

namespace EllipticSource

variable {I : Type}

/-- The last line has weight zero. The two lines in a plane carry opposite weights. -/
private def weight (k : I → ℕ) : Option (I ⊕ I) → ℤ
  | none => 0
  | some (.inl i) => k i
  | some (.inr i) => -(k i : ℤ)

private theorem weight_injective {k : I → ℕ} (hk : Function.Injective k) (hp : ∀ i, 0 < k i) :
    Function.Injective (weight k) := by
  rintro (_ | (i | i)) (_ | (l | l)) h <;> simp [weight, hk.eq_iff] at h ⊢
  all_goals first | assumption | (have := hp i; omega) | (have := hp l; omega)

/-- On the circle `z / star z` is the square of `z`. A nonzero power of the circle
is surjective, so some point distinguishes any two different exponents. -/
private theorem angular_separates {a b : ℤ} (hab : a ≠ b) :
    ∃ z : ComplexWeil, (z / star z) ^ a ≠ (z / star z) ^ b := by
  let : NeZero (2 * (a - b)) := ⟨by omega⟩
  obtain ⟨t, ht⟩ := (Circle.isQuotientCoveringMap_zpow (2 * (a - b))).surjective (-1)
  have hc : star (Circle.toUnits t) = (Circle.toUnits t)⁻¹ := by
    rw [← map_inv]
    exact Units.ext (Circle.coe_inv_eq_conj t).symm
  refine ⟨Circle.toUnits t, fun he => ?_⟩
  have h : Circle.toUnits (-1) = 1 := by
    rw [← ht, map_zpow, zpow_mul, zpow_ofNat, sq, ← div_inv_eq_mul, ← hc,
      zpow_sub, he, mul_inv_cancel]
  have : (-1 : ℂ) = 1 := congrArg Units.val h
  norm_num at this

private def coordinates (I : Type) : OddSpace I ≃ₗ[ℂ] (Option (I ⊕ I) → ℂ) where
  toFun x j := match j with
    | none => x.2
    | some (.inl i) => (x.1 i).1
    | some (.inr i) => (x.1 i).2
  invFun v := (fun i => (v (some (.inl i)), v (some (.inr i))), v none)
  left_inv _ := rfl
  right_inv _ := by funext j; rcases j with _ | (i | i) <;> rfl
  map_add' _ _ := by funext j; rcases j with _ | (i | i) <;> rfl
  map_smul' _ _ := by funext j; rcases j with _ | (i | i) <;> rfl

private theorem on_complex (k : I → ℕ) (z : ComplexWeil) (x : OddSpace I) (i : Option (I ⊕ I)) :
    coordinates I (diagonalAction (fun l => planeCharacter (k l) z) x) i =
      ((z / star z) ^ weight k i : ℂˣ).val * coordinates I x i := by
  rcases i with _ | (i | i)
  · rw [weight, zpow_zero, Units.val_one, one_mul]; rfl
  · rw [weight, zpow_natCast]; rfl
  · rw [weight, zpow_neg, zpow_natCast]; rfl

variable [Fintype I] {k : I → ℕ} {s : ℤˣ}

/-- The determinant normalization has no effect on commutation. -/
private theorem commutes_block (g : single k s) (w : RealWeil) (x : OddSpace I) :
    g.val.val (block k s w x) = block k s w (g.val.val x) := by
  have h := Subgroup.mem_centralizer_iff.mp g.property _ ⟨w, rfl⟩
  rw [← parameter_cancel, ← parameter_cancel k s w (g.val.val x), map_smul]
  exact congrArg (fun u : Proper I s => letter (orientation I s) w • u.val x) h.symm

/-- Each nonzero matrix entry would identify the characters of its row and column. -/
private theorem commutes_torus (hk : Function.Injective k) (hp : ∀ i, 0 < k i)
    (g : single k s) (a : I → ℂˣ) : Function.Commute g.val.val (diagonalAction a) := by
  classical
  let A := coordinates I
  let F := A.toLinearMap ∘ₗ g.val.val.toLinearMap ∘ₗ A.symm.toLinearMap
  let d := fun i => F (Pi.single i 1) i
  have hF : LinearMap.toMatrix' F = Matrix.diagonal d := by
    ext i l
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    by_cases hil : i = l
    · subst l
      exact (ite_eq_left rfl).symm
    rw [ite_eq_right hil]
    obtain ⟨z, hz⟩ := angular_separates ((weight_injective hk hp).ne (Ne.symm hil))
    let b := fun j => planeCharacter (k j) z
    let x := A.symm (Pi.single l 1)
    have hx : coordinates I x = Pi.single l 1 := A.apply_symm_apply _
    have he : diagonalAction b x = ((z / star z) ^ weight k l : ℂˣ).val • x := by
      apply (coordinates I).injective
      rw [map_smul, hx]
      funext j
      rw [on_complex, hx]
      by_cases hj : j = l <;> simp [hj]
    have hc (y : OddSpace I) : block k s (ofComplex z) y = diagonalAction b y := by
      simp only [block_apply, plane_formula, letter_apply, show (ofComplex z).parity = false from rfl,
        Bool.false_eq_true, ite_false, one_mul]
      rfl
    have h := commutes_block g (ofComplex z) x
    rw [hc, hc, he, map_smul] at h
    have h' := congrArg (fun y => coordinates I y i) h
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, on_complex, b] at h'
    exact (mul_eq_mul_right_iff.mp h').resolve_left (fun e => hz (Units.ext e))
  have hd (x : OddSpace I) (i) : coordinates I (g.val.val x) i = d i * coordinates I x i := by
    have h := Matrix.mulVec_diagonal d (A x) i
    rw [← hF, LinearMap.toMatrix'_mulVec] at h
    change A (g.val.val (A.symm (A x))) i = _ at h
    rwa [A.symm_apply_apply] at h
  intro x
  apply (coordinates I).injective
  funext i
  rw [hd]
  rcases i with _ | (i | i)
  · exact (hd x none).symm
  · change _ * ((a i).val * _) = (a i).val * coordinates I (g.val.val x) (some (.inl i))
    rw [hd, mul_left_comm]; rfl
  · change _ * (((a i)⁻¹).val * _) = ((a i)⁻¹).val * coordinates I (g.val.val x) (some (.inr i))
    rw [hd, mul_left_comm]; rfl

/-- Express the odd torus comparison with the bilinear form used by `Proper`. -/
private theorem torus (I : Type) [Fintype I] (s : ℤˣ) :
    {f ∈ Set.range (fun u : Proper I s => fun x => u.val x) |
      ∀ a : I → ℂˣ, Function.Commute f (diagonalAction a)} = Set.range diagonalAction := by
  have hs : ((s : ℤ) : ℂ) ≠ 0 := by exact_mod_cast s.ne_zero
  rw [← realEllipticComponent I _ hs]
  have he : Set.range (fun u : Proper I s => fun x => u.val x) =
      properActions (quadratic I ((s : ℤ) : ℂ)) := by
    ext f
    constructor
    · rintro ⟨u, rfl⟩
      have h : LinearEquiv.det u.val = 1 := u.property.2
      refine ⟨⟨⟨u.val, (preserves_iff _ _).mp u.property.1⟩, ?_⟩, rfl⟩
      exact (LinearEquiv.coe_det u.val).symm.trans (congrArg Units.val h)
    · rintro ⟨⟨u, h⟩, rfl⟩
      refine ⟨⟨u.toLinearEquiv, (preserves_iff _ _).mpr u.map_app, ?_⟩, rfl⟩
      apply Units.ext
      rw [LinearEquiv.coe_det]
      exact h
  rw [he]

omit [Fintype I] in
private theorem diagonal_sign (a : I → ℤˣ) (b : I → ℂˣ)
    (hb : ∀ i, (b i).val = ((a i : ℤ) : ℂ)) : diagonalAction b = signScale a := by
  funext x
  refine Prod.ext (funext fun i => ?_) rfl
  have hi : ((b i)⁻¹).val = ((a i : ℤ) : ℂ) := by
    rw [Units.val_inv_eq_inv_val, hb]
    rcases Int.units_eq_one_or (a i) with h | h <;> simp [h]
  exact Prod.ext (congrArg (· * (x.1 i).1) (hb i)) (congrArg (· * (x.1 i).2) hi)

/-- Commutation with the exchange at `j` makes the two reciprocal entries equal. -/
private theorem exhaustion (hk : Function.Injective k) (hp : ∀ i, 0 < k i) (g : single k s) :
    ∃ a, ∀ x, g.val.val x = signScale a x := by
  have hm : (fun x => g.val.val x) ∈ Set.range diagonalAction := by
    rw [← torus I s]
    exact ⟨⟨g.val, rfl⟩, commutes_torus hk hp g⟩
  obtain ⟨b, hb⟩ := hm
  have hg (x) : g.val.val x = diagonalAction b x := (congrFun hb x).symm
  have hsign (i : I) : ∃ u : ℤˣ, (b i).val = ((u : ℤ) : ℂ) := by
    have h := commutes_block g j (fun _ => (1,1), 0)
    rw [hg, hg] at h
    have hi : (b i).val = ((b i)⁻¹).val := by
      simpa [diagonalAction, pairScale, block_apply, twoDimensionalAction_j] using
        congrArg (fun y : OddSpace I => (y.1 i).1) h
    have hs : (b i).val ^ 2 = 1 := by
      rw [sq]
      exact (congrArg ((b i).val * ·) hi).trans (Units.mul_inv (b i))
    rcases sq_eq_one_iff.mp hs with e | e
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  choose a ha using hsign
  exact ⟨a, fun x => (hg x).trans (congrFun (diagonal_sign a b ha) x)⟩

/-- Independent signs belong to the odd torus and commute with each plane action. -/
private theorem realization (k : I → ℕ) (s : ℤˣ) (a : I → ℤˣ) :
    ∃ g : single k s, ∀ x, g.val.val x = signScale a x := by
  have hm : signScale a ∈ Set.range diagonalAction := by
    let b := fun i => Units.map (Int.castRingHom ℂ).toMonoidHom (a i)
    exact ⟨b, diagonal_sign a b (fun _ => rfl)⟩
  rw [← torus I s] at hm
  obtain ⟨u, hu⟩ := hm.1
  have he (x) : u.val x = signScale a x := congrFun hu x
  refine ⟨⟨u, ?_⟩, he⟩
  rw [Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  intro w
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change letter (orientation I s) w • block k s w (u.val x) =
    u.val (letter (orientation I s) w • block k s w x)
  rw [map_smul, he, he]
  apply congrArg (letter (orientation I s) w • ·)
  refine Prod.ext (funext fun i => ?_) rfl
  exact map_smul (twoDimensionalAction (planeCharacter (k i)) w) _ _

end EllipticSource

open EllipticSource

/-- For distinct positive weights the centralizer consists precisely of the
independent plane signs fixing the distinguished axis. -/
theorem realEllipticSource : RealEllipticSourceStatement := by
  intro I _ k s hk hp
  choose e he using realization k s
  have hmul (a b : I → ℤˣ) : e (a * b) = e a * e b := by
    refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => ?_))
    change (e (a * b)).val.val x = (e a).val.val ((e b).val.val x)
    rw [he, he, he]
    exact Prod.ext (funext fun i => by simp [signScale, mul_smul]) rfl
  have hinj : Function.Injective e := by
    intro a b h
    funext i
    apply Units.ext
    apply Int.cast_injective (α := ℂ)
    have heq := he a (fun _ => (1,1), 0)
    rw [h, he] at heq
    simpa [signScale] using congrArg (fun x : OddSpace I => (x.1 i).1) heq.symm
  have hsurj : Function.Surjective e := by
    intro g
    obtain ⟨a, ha⟩ := exhaustion hk hp g
    exact ⟨a, Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => (he a x).trans (ha x).symm))⟩
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' e hmul) ⟨hinj, hsurj⟩, he⟩

end Langlands.Endoscopy.Real
