import Langlands.Endoscopy.Real.RealTorusLiftStatement

/-! # Construction of the outer-equivariant elliptic torus lift -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil

namespace EllipticLift

variable {m : ℕ}

private def scale (a : ℂˣ) : Module.End ℂ (ℂ × ℂ) where
  toFun := pairScale a
  map_add' x y := by simp [pairScale, mul_add]
  map_smul' c x := by simp [pairScale, mul_left_comm]

private theorem scale_mul (a b : ℂˣ) (v : ℂ × ℂ) :
    pairScale (a * b) v = pairScale a (pairScale b v) := by
  simp [pairScale, mul_assoc, mul_left_comm]

private theorem weil_scale (b : ℕ) (w : RealWeil) (t : EllipticDual m) (i : Half m)
    (v : ℂ × ℂ) :
    twoDimensionalAction (planeCharacter b) w (pairScale (t i) v) =
      pairScale (ellipticAction m w t i) (twoDimensionalAction (planeCharacter b) w v) := by
  rw [ellipticAction_apply, twoDimensionalAction_apply, twoDimensionalAction_apply]
  cases w.parity <;> simp [pairScale, mul_left_comm]

/-- The action of the torus L-group on one hyperbolic pair. -/
private def block (i : Half m) : Representation ℂ (EllipticLGroup m) (ℂ × ℂ) where
  toFun x := scale (x.left i) * twoDimensionalAction (planeCharacter (torusRho m i)) x.right
  map_one' := by
    apply LinearMap.ext
    intro v
    change pairScale 1 (twoDimensionalAction (planeCharacter (torusRho m i)) 1 v) = v
    simp [pairScale]
  map_mul' x y := by
    apply LinearMap.ext
    intro v
    let A := twoDimensionalAction (planeCharacter (torusRho m i))
    change pairScale (x.left i * ellipticAction m x.right y.left i) (A (x.right * y.right) v) =
      pairScale (x.left i) (A x.right (pairScale (y.left i) (A y.right v)))
    rw [scale_mul, map_mul, Module.End.mul_apply, weil_scale]

private theorem block_apply (x : EllipticLGroup m) (i : Half m) (v : ℂ × ℂ) :
    block i x v = pairScale (x.left i)
      (twoDimensionalAction (planeCharacter (torusRho m i)) x.right v) := rfl

private theorem block_formula (x : EllipticLGroup m) (i : Half m) (v : ℂ × ℂ) :
    block i x v = pairScale (x.left i * planeCharacter (torusRho m i) x.right.complexPart)
      (if x.right.parity then v.swap else v) := by
  rw [block_apply, scale_mul, twoDimensionalAction_apply, planeCharacter_neg_one,
    planeCharacter_star, Units.val_one, mul_one]
  cases x.right.parity <;> rfl

private theorem det_block (x : EllipticLGroup m) (i : Half m) :
    LinearMap.det (block i x) = if x.right.parity then (-1 : ℂ) else 1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, block_formula]
  generalize x.left i * planeCharacter (torusRho m i) x.right.complexPart = a
  cases x.right.parity <;> simp [pairScale]

private def crossPair (v w : ℂ × ℂ) := v.1 * w.2 + v.2 * w.1

private theorem block_isometry (x : EllipticLGroup m) (i : Half m) (v w : ℂ × ℂ) :
    crossPair (block i x v) (block i x w) = crossPair v w := by
  have hs (a : ℂˣ) (p q : ℂ × ℂ) : crossPair (pairScale a p) (pairScale a q) = crossPair p q := by
    calc
      _ = a.val * (a⁻¹).val * crossPair p q := by unfold crossPair pairScale; ring
      _ = _ := by rw [Units.mul_inv, one_mul]
  rw [block_formula, block_formula, hs]
  cases x.right.parity <;> simp [crossPair, add_comm]

private theorem pairing_eq (v w : Space m ℂ) :
    pairing m (1 : ℂˣ) v w = ∑ i, crossPair (torusPairs m v i) (torusPairs m w i) := by
  rw [Fintype.sum_option]
  simp only [pairing, crossPair, torusPairs, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Units.val_one]
  ring

private def blockEquiv (x : EllipticLGroup m) (i : Half m) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) :=
  LinearEquiv.ofLinearMap (block i x) (block i x⁻¹)
    (by change block i x * block i x⁻¹ = 1; rw [← map_mul, mul_inv_cancel, map_one])
    (by change block i x⁻¹ * block i x = 1; rw [← map_mul, inv_mul_cancel, map_one])

private def op (x : EllipticLGroup m) : Space m ℂ ≃ₗ[ℂ] Space m ℂ :=
  ((torusPairs m).trans (LinearEquiv.piCongrRight (blockEquiv x))).trans (torusPairs m).symm

private theorem op_apply (x : EllipticLGroup m) (v : Space m ℂ) (i : Half m) :
    torusPairs m (op x v) i = block i x (torusPairs m v i) := by
  simp only [op, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

private theorem op_isometry (x : EllipticLGroup m) (v w : Space m ℂ) :
    pairing m (1 : ℂˣ) (op x v) (op x w) = pairing m (1 : ℂˣ) v w := by
  rw [pairing_eq, pairing_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [op_apply, op_apply, block_isometry]

/-- The standard orthogonal representation before separating the determinant component. -/
private def orthogonal (m : ℕ) : EllipticLGroup m →* full m (1 : ℂˣ) :=
  MonoidHom.mk' (fun x => ⟨op x, op_isometry x⟩) (by
    intro x y
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    apply (torusPairs m).injective
    funext i
    change torusPairs m (op (x * y) v) i = torusPairs m (op x (op y v)) i
    rw [op_apply, op_apply, op_apply, map_mul, Module.End.mul_apply])

private theorem det_orthogonal (x : EllipticLGroup m) :
    (det m (1 : ℂˣ) (orthogonal m x)).val =
      (if x.right.parity then (-1 : ℂ) else 1) ^ (m + 1) := by
  let e := (torusPairs m).trans (LinearEquiv.funCongrLeft ℂ (ℂ × ℂ) (finSuccEquiv m))
  have h (v : Space m ℂ) (i : Fin (m + 1)) :
      e (op x v) i = block (finSuccEquiv m i) x (e v i) := op_apply x v _
  have hc : e.toLinearMap ∘ₗ (op x).toLinearMap ∘ₗ e.symm.toLinearMap =
      LinearMap.piMap (fun i : Fin (m + 1) => block (finSuccEquiv m i) x) := by
    apply LinearMap.ext
    intro v
    funext i
    change e (op x (e.symm v)) i = block (finSuccEquiv m i) x (v i)
    rw [h, e.apply_symm_apply]
  change (LinearEquiv.det (op x)).val = _
  rw [LinearEquiv.coe_det, ← LinearMap.det_conj _ e, hc,
    Correspondence.AssemblyDeterminant.det_piMap_fin]
  simp only [det_block, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable {χ : RealWeil →* ℤˣ}

private theorem sign_formula (hj : χ j = (-1 : ℤˣ) ^ (m + 1)) (w : RealWeil) :
    ((χ w : ℤ) : ℂ) = (if w.parity then (-1 : ℂ) else 1) ^ (m + 1) := by
  have ht (z : ComplexWeil) : χ (ofComplex z) = 1 := by
    obtain ⟨y, hy⟩ := IsAlgClosed.isSquare (z : ℂ)
    have hy0 : y ≠ 0 := fun h => z.ne_zero (hy.trans (by simp [h]))
    let t := Units.mk0 y hy0
    have he : z = t * t := Units.ext hy
    rw [he, map_mul, map_mul, Int.units_mul_self]
  rcases cases_complex_j w with h | h
  · rw [h, ht]
    simp [show (ofComplex w.complexPart).parity = false from rfl]
  · rw [h, map_mul, ht, one_mul, hj]
    simp [show (ofComplex w.complexPart * j).parity = true from rfl]

private theorem exists_lift (hj : χ j = (-1 : ℤˣ) ^ (m + 1)) :
    ∃ f : EllipticLift m χ, IsEllipticLift f := by
  let p : EllipticLGroup m →* RealWeil := SemidirectProduct.rightHom
  let η := χ.comp p
  let ρ : OrthogonalImage m η := ⟨orthogonal m,
    fun x => (det_orthogonal x).trans (sign_formula hj x.right).symm⟩
  obtain ⟨e, he⟩ := (orthogonalSection m η).1
  obtain ⟨φ, hφ⟩ := e.surjective ρ
  have hrep : φ.toFull = orthogonal m := (he φ).symm.trans (congrArg Subtype.val hφ)
  let q : (dual m ⋊[EvenOrthogonal.twist m η] EllipticLGroup m) →*
      dual m ⋊[EvenOrthogonal.twist m χ] RealWeil :=
    SemidirectProduct.map (MonoidHom.id _) p (fun _ => rfl)
  refine ⟨q.comp φ.val, fun x => ?_, fun x v i => ?_⟩
  · exact congrArg p (show (φ.val x).right = x from DFunLike.congr_fun φ.property x)
  · change torusPairs m ((φ.toFull x).val v) i = _
    rw [hrep]
    exact op_apply x v i

end EllipticLift

variable {m : ℕ} {χ : RealWeil →* ℤˣ} {f : EllipticLift m χ}

/-- The first coordinate on each pair detects the torus part of a kernel element. -/
theorem IsEllipticLift.injective (hf : IsEllipticLift f) : Function.Injective f := by
  apply (injective_iff_map_eq_one f).mpr
  intro x hx
  have hr : x.right = 1 := by rw [← hf.1, hx]; rfl
  refine SemidirectProduct.ext ?_ hr
  funext i
  let v := (torusPairs m).symm (fun _ => (1, 0))
  have h := hf.2 x v i
  rw [hx, map_one, hr, map_one] at h
  change torusPairs m v i = pairScale (x.left i) (torusPairs m v i) at h
  apply Units.ext
  simpa [v, pairScale] using congrArg Prod.fst h.symm

private theorem swap_last (a : ℂˣ) (w : RealWeil) (v : ℂ × ℂ) :
    pairScale a⁻¹ (twoDimensionalAction (planeCharacter 0) w v.swap) =
      (pairScale a (twoDimensionalAction (planeCharacter 0) w v)).swap := by
  have ht (z : ComplexWeil) : planeCharacter 0 z = 1 := pow_zero _
  simp only [twoDimensionalAction_apply, ht, Units.val_one, one_mul]
  cases w.parity <;> simp [pairScale]

private theorem intertwine_epsilon (hf : IsEllipticLift f) (x : EllipticLGroup m) :
    standard m χ (f (ellipticOuter m x)) * epsilon m (1 : ℂˣ) =
      epsilon m (1 : ℂˣ) * standard m χ (f x) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  apply (torusPairs m).injective
  funext i
  change torusPairs m ((standard m χ (f (ellipticOuter m x))).val ((epsilon m (1 : ℂˣ)).val v)) i =
    torusPairs m ((epsilon m (1 : ℂˣ)).val ((standard m χ (f x)).val v)) i
  cases i with
  | some i =>
    have hs (y : Space m ℂ) : torusPairs m ((epsilon m (1 : ℂˣ)).val y) (some i) =
        torusPairs m y (some i) := by simp [torusPairs, epsilon, EvenOrthogonal.reflect]
    rw [hf.2, hs, hs, hf.2]
    rfl
  | none =>
    have hs (y : Space m ℂ) : torusPairs m ((epsilon m (1 : ℂˣ)).val y) none =
        (torusPairs m y none).swap := by
      simp [torusPairs, epsilon, EvenOrthogonal.reflect, sub_eq_add_neg]
    rw [hf.2, hs, hs, hf.2]
    exact swap_last (x.left none) x.right (torusPairs m v none)

/-- The outer reflection commutes with the component correction in the standard realization. -/
theorem IsEllipticLift.outer (hf : IsEllipticLift f) (x : EllipticLGroup m) :
    (f (ellipticOuter m x)).left = dualAction m (-1) (f x).left := by
  have h := intertwine_epsilon hf x
  change (f (ellipticOuter m x)).left.val * component m (1 : ℂˣ) (χ (f (ellipticOuter m x)).right) *
      epsilon m 1 = epsilon m 1 * ((f x).left.val * component m 1 (χ (f x).right)) at h
  have hc : component m (1 : ℂˣ) (χ x.right) * epsilon m 1 =
      epsilon m 1 * component m 1 (χ x.right) := by
    rcases Int.units_eq_one_or (χ x.right) with hχ | hχ <;> simp [hχ, component]
  rw [hf.1, hf.1, show (ellipticOuter m x).right = x.right from rfl,
    mul_assoc, hc, ← mul_assoc, ← mul_assoc] at h
  apply Subtype.ext
  rw [dualAction, action_neg_one, eq_mul_inv_iff_mul_eq]
  exact mul_right_cancel h

/-- The elliptic torus lift with the prescribed pair swaps and outer equivariance. -/
theorem realTorusLift : RealTorusLiftStatement := by
  intro m χ hj
  obtain ⟨f, hf⟩ := EllipticLift.exists_lift hj
  exact ⟨f, hf, hf.injective, hf.outer⟩

end Langlands.Endoscopy.Real
