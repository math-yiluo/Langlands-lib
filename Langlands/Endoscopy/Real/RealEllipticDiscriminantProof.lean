import Langlands.Endoscopy.Real.RealEllipticDiscriminantStatement
import Langlands.Endoscopy.Real.RealEllipticDenominatorProof

/-! # The twisted determinant modulo the full diagonal Lie algebra -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticDenominator

namespace EllipticDiscriminant

variable {m : ℕ}

/- The exchange on the distinguished plane commutes with opposition. -/
private def exchange : Index m → Index m
  | .inl none => .inr none
  | .inr none => .inl none
  | i => i

private theorem exchange_twice : Function.Involutive (exchange (m := m)) := by
  rintro ((_ | i) | (_ | i)) <;> rfl

private theorem exchange_swap (i : Index m) : exchange i.swap = (exchange i).swap := by
  rcases i with (_ | i) | (_ | i) <;> rfl

private def wt (a : Points m) : Index m → ℂˣ
  | .inl i => a i
  | .inr i => (a i)⁻¹

private theorem wt_swap (a : Points m) (i : Index m) : wt a i.swap = (wt a i)⁻¹ := by
  cases i <;> simp [wt]

private theorem wt_inv_swap (a : Points m) (i : Index m) : wt a⁻¹ i.swap = wt a i := by
  cases i <;> simp [wt]

private theorem action_entry (a : Points m) (x : Space m ℂ) (i : Index m) :
    action a x i = (wt a i).val * x (exchange i) := by
  rcases i with (_ | i) | (_ | i) <;> rfl

private theorem action_axis (a : Points m) (j : Index m) :
    action a (Pi.single (exchange j) 1) = (wt a j).val • Pi.single j 1 := by
  funext i
  rw [action_entry]
  by_cases h : i = j
  · simp [h]
  · simp [h, exchange_twice.injective.ne h]

private theorem entry_adjoint (a : Points m) (X : Operators m) (i j : Index m) :
    entry (adjoint a X) i j = (wt a i / wt a j).val * entry X (exchange i) (exchange j) := by
  have h := congrFun (adjoint_apply a X (Pi.single (exchange j) 1)) i
  rw [action_axis, map_smul, action_entry] at h
  change (wt a j).val * entry (adjoint a X) i j = (wt a i).val * entry X _ _ at h
  apply mul_left_cancel₀ (wt a j).ne_zero
  rw [h, ← mul_assoc, ← Units.val_mul, mul_div_cancel]

private theorem stable (a : Points m) : Stable a where
  lie X hX := by
    intro i j
    rw [entry_adjoint, entry_adjoint, wt_swap, wt_swap, inv_div_inv, exchange_swap,
      exchange_swap, hX (exchange i) (exchange j), mul_neg]
  torus := by
    intro X hX i j hij
    change entry (adjoint a X.val) i j = 0
    rw [entry_adjoint, hX _ _ (exchange_twice.injective.ne hij), mul_zero]

/- Construct operators entrywise and use the order reversed by opposition. -/
private def fromEntries (f : Index m → Index m → ℂ) : Operators m :=
  Matrix.toLin' (Matrix.of f)

private theorem entry_fromEntries (f : Index m → Index m → ℂ) (i j : Index m) :
    entry (fromEntries f) i j = f i j := by
  change LinearMap.toMatrix' (Matrix.toLin' (Matrix.of f)) i j = _
  rw [LinearMap.toMatrix'_toLin']
  rfl

private theorem entries_ext {X Y : Operators m} (h : ∀ i j, entry X i j = entry Y i j) :
    X = Y :=
  LinearMap.toMatrix'.injective (Matrix.ext h)

private theorem position_swap (i : Index m) : position m i + position m i.swap = 2 * m + 1 := by
  rcases i with (_ | i) | (_ | i) <;> simp [position] <;> omega

private theorem position_inj : Function.Injective (position m) := by
  intro i j h
  rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
    simp [position] at h ⊢ <;> omega

private theorem swap_lt (i j : Index m) :
    position m i.swap < position m j.swap ↔ position m j < position m i := by
  have hi := position_swap i
  have hj := position_swap j
  omega

/-- Conjugation by the simultaneous exchange of all opposite axes. -/
private def reversal (m : ℕ) : Module.End ℂ (skew m) where
  toFun X := ⟨fromEntries (fun i j => entry X.val i.swap j.swap), by
    intro i j
    rw [entry_fromEntries, entry_fromEntries, X.property i.swap j.swap]⟩
  map_add' X Y := by
    apply Subtype.ext
    exact map_add Matrix.toLin' (Matrix.of fun i j : Index m => entry X.val i.swap j.swap)
      (Matrix.of fun i j : Index m => entry Y.val i.swap j.swap)
  map_smul' c X := by
    apply Subtype.ext
    exact map_smul Matrix.toLin' c (Matrix.of fun i j : Index m => entry X.val i.swap j.swap)

private theorem entry_reversal (X : skew m) (i j : Index m) :
    entry (reversal m X).val i j = entry X.val i.swap j.swap :=
  entry_fromEntries (fun r c => entry X.val r.swap c.swap) i j

/-- Add a strictly lower triangular matrix and a reversed one. -/
private def combine (m : ℕ) : (lower m × lower m) →ₗ[ℂ] skew m :=
  let incl : lower m →ₗ[ℂ] skew m := Submodule.inclusion (fun _ h => h.2)
  incl.coprod ((reversal m).comp incl)

private theorem entry_combine (p : lower m × lower m) (i j : Index m) :
    entry (combine m p).val i j = entry p.1.val i j + entry p.2.val i.swap j.swap :=
  congrArg (entry p.1.val i j + ·) (entry_reversal ⟨p.2.val, p.2.property.2⟩ i j)

/-- Strict lower truncation preserves skewness because reflection across the
antidiagonal preserves the strict lower triangle. -/
private def lowerPart (X : skew m) : lower m :=
  ⟨fromEntries (fun i j => if position m j < position m i then entry X.val i j else 0), by
    constructor
    · intro i j hij
      rw [entry_fromEntries, ite_eq_right (not_lt.mpr hij)]
    · intro i j
      simp only [entry_fromEntries, swap_lt, X.property i j]
      split <;> simp⟩

private theorem entry_lowerPart (X : skew m) (i j : Index m) :
    entry (lowerPart X).val i j = if position m j < position m i then entry X.val i j else 0 :=
  entry_fromEntries (fun r c => if position m c < position m r then entry X.val r c else 0) i j

private theorem lower_ext {X Y : lower m}
    (h : ∀ i j, position m j < position m i → entry X.val i j = entry Y.val i j) : X = Y := by
  apply Subtype.ext
  apply entries_ext
  intro i j
  rcases lt_or_ge (position m j) (position m i) with hij | hij
  · exact h i j hij
  · rw [X.property.1 i j hij, Y.property.1 i j hij]

private theorem combine_injective (p q : lower m × lower m)
    (h : combine m p - combine m q ∈ diagonal m) : p = q := by
  have eq (i j : Index m) (hij : i ≠ j) :
      entry (combine m p).val i j = entry (combine m q).val i j :=
    sub_eq_zero.mp (h i j hij)
  apply Prod.ext
  · apply lower_ext
    intro i j hij
    have e := eq i j (fun h => hij.ne' (congrArg (position m) h))
    have hs := (swap_lt i j).mpr hij
    rwa [entry_combine, entry_combine, p.2.property.1 _ _ hs.le, q.2.property.1 _ _ hs.le,
      add_zero, add_zero] at e
  · apply lower_ext
    intro i j hij
    have hs := (swap_lt i j).mpr hij
    have e := eq i.swap j.swap (fun h => hs.ne (congrArg (position m) h))
    rwa [entry_combine, entry_combine, p.1.property.1 _ _ hs.le, q.1.property.1 _ _ hs.le,
      zero_add, zero_add, Sum.swap_swap, Sum.swap_swap] at e

private theorem combine_surjective (X : skew m) :
    ∃ p, combine m p - X ∈ diagonal m := by
  refine ⟨(lowerPart X, lowerPart (reversal m X)), ?_⟩
  intro i j hij
  change entry (combine m _).val i j - entry X.val i j = 0
  apply sub_eq_zero.mpr
  rw [entry_combine]
  simp only [entry_lowerPart, entry_reversal, Sum.swap_swap, swap_lt]
  rcases lt_or_gt_of_ne (position_inj.ne hij) with h | h <;> simp [h, h.not_gt]

/- A linear parametrization of representatives identifies the difference on the
quotient with the product of two endomorphisms. -/
private theorem quotientDet_eq {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (p : Submodule ℂ V)
    (f : Module.End ℂ V) (hf : p ≤ p.comap f)
    (g₁ g₂ : Module.End ℂ W) (c : (W × W) →ₗ[ℂ] V)
    (hi : ∀ x y, c x - c y ∈ p → x = y) (hs : ∀ z, ∃ x, c x - z ∈ p)
    (he : ∀ x, c (LinearMap.prodMap g₁ g₂ x) = c x - f (c x)) :
    quotientDet p f hf = LinearMap.det g₁ * LinearMap.det g₂ := by
  let g := LinearMap.prodMap g₁ g₂
  have hb : Function.Bijective (p.mkQ.comp c) := by
    constructor
    · intro x y h
      exact hi x y ((Submodule.Quotient.eq p).mp h)
    · intro z
      obtain ⟨y, rfl⟩ := p.mkQ_surjective z
      obtain ⟨x, hx⟩ := hs y
      exact ⟨x, (Submodule.Quotient.eq p).mpr hx⟩
  let e : (W × W) ≃ₗ[ℂ] (V ⧸ p) := LinearEquiv.ofBijective (p.mkQ.comp c) hb
  have heq : LinearMap.id - p.mapQ p f hf = e.toLinearMap ∘ₗ g ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    change e x - p.mapQ p f hf (e x) = e (g (e.symm (e x)))
    rw [e.symm_apply_apply]
    change p.mkQ (c x) - p.mapQ p f hf (p.mkQ (c x)) = p.mkQ (c (g x))
    rw [he, map_sub]
    rfl
  rw [quotientDet, heq, LinearMap.det_conj]
  exact LinearMap.det_prodMap g₁ g₂

/- Exchanging every pair of axes converts the weights for a⁻¹ into those for a. -/
private theorem combine_difference (a : Points m) (h : Stable a)
    (ha : ∀ X ∈ lower m, adjoint a X ∈ lower m)
    (hi : ∀ X ∈ lower m, adjoint a⁻¹ X ∈ lower m) (p : lower m × lower m) :
    combine m (LinearMap.prodMap (difference a ha) (difference a⁻¹ hi) p) =
      combine m p - (adjoint a).restrict h.lie (combine m p) := by
  apply Subtype.ext
  apply entries_ext
  intro i j
  rw [entry_combine]
  change (entry p.1.val i j - entry (adjoint a p.1.val) i j) +
    (entry p.2.val i.swap j.swap - entry (adjoint a⁻¹ p.2.val) i.swap j.swap) =
    entry (combine m p).val i j - entry (adjoint a (combine m p).val) i j
  rw [← add_sub_add_comm, entry_adjoint, entry_adjoint, entry_adjoint, entry_combine,
    entry_combine, wt_inv_swap, wt_inv_swap, exchange_swap, exchange_swap, mul_add]

private theorem finite_lower (m : ℕ) : FiniteDimensional ℂ ↥(lower m) :=
  FiniteDimensional.finiteDimensional_submodule (lower m)

private theorem det_difference (a : Points m) (h : Stable a)
    (ha : ∀ X ∈ lower m, adjoint a X ∈ lower m)
    (hi : ∀ X ∈ lower m, adjoint a⁻¹ X ∈ lower m) :
    discriminant a h = LinearMap.det (M := ↥(lower m)) (difference a ha) *
      LinearMap.det (M := ↥(lower m)) (difference a⁻¹ hi) :=
  @quotientDet_eq ↥(skew m) ↥(lower m) inferInstance inferInstance inferInstance
    inferInstance (finite_lower m)
    (diagonal m) ((adjoint a).restrict h.lie) h.torus
    (difference a ha) (difference a⁻¹ hi) (combine m)
    combine_injective combine_surjective (combine_difference a h ha hi)

end EllipticDiscriminant

open EllipticDiscriminant

/-- The two opposite triangular spaces give the twisted discriminant for every point. -/
theorem realEllipticDiscriminant : RealEllipticDiscriminantStatement := by
  intro m a
  obtain ⟨ha, da⟩ := realEllipticDenominator m a
  obtain ⟨hi, di⟩ := realEllipticDenominator m a⁻¹
  refine ⟨stable a, ?_⟩
  rw [det_difference a (stable a) ha hi, da, di]

end Langlands.Endoscopy.Real
