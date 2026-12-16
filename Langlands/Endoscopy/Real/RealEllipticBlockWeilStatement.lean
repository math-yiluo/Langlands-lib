import Langlands.Endoscopy.Real.RealEllipticComponentStatement

/-! # The Weil parameter on the two odd sign spaces -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil EllipticInvolution EllipticComponent

namespace EllipticBlockWeil

variable {I : Type} {m : ℕ}

/-- The character trivial on the complex subgroup with prescribed sign at `j`. -/
def letter (s : ℤˣ) : RealWeil →* ℂ where
  toFun w := if w.parity then ((s : ℤ) : ℂ) else 1
  map_one' := rfl
  map_mul' w v := by
    rw [parity_mul]
    rcases Int.units_eq_one_or s with rfl | rfl <;> cases w.parity <;> cases v.parity <;> simp

theorem letter_apply (s : ℤˣ) (w : RealWeil) :
    letter s w = if w.parity then ((s : ℤ) : ℂ) else 1 := rfl

theorem letter_sq (s : ℤˣ) (w : RealWeil) : letter s w * letter s w = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> cases hw : w.parity <;> simp [letter, hw]

def planes (k : I → ℕ) (w : RealWeil) : Module.End ℂ (I → ℂ × ℂ) :=
  LinearMap.piMap (fun i => twoDimensionalAction (planeCharacter (k i)) w)

def block (k : I → ℕ) (s : ℤˣ) : Representation ℂ RealWeil (OddSpace I) where
  toFun w := (planes k w).prodMap (letter s w • LinearMap.id)
  map_one' := by
    apply LinearMap.ext
    intro x
    refine Prod.ext (funext fun i => ?_) ?_
    · change twoDimensionalAction (planeCharacter (k i)) 1 (x.1 i) = x.1 i
      rw [map_one]; rfl
    · change letter s 1 * x.2 = x.2
      rw [map_one, one_mul]
  map_mul' w u := by
    apply LinearMap.ext
    intro x
    refine Prod.ext (funext fun i => ?_) ?_
    · change twoDimensionalAction (planeCharacter (k i)) (w * u) (x.1 i) =
        twoDimensionalAction (planeCharacter (k i)) w
          (twoDimensionalAction (planeCharacter (k i)) u (x.1 i))
      rw [map_mul]; rfl
    · change letter s (w * u) * x.2 = letter s w * (letter s u * x.2)
      rw [map_mul, mul_assoc]

theorem block_apply (k : I → ℕ) (s : ℤˣ) (w : RealWeil) (x : OddSpace I) :
    block k s w x = (fun i => twoDimensionalAction (planeCharacter (k i)) w (x.1 i),
      letter s w * x.2) := rfl

theorem plane_formula (b : ℕ) (w : RealWeil) (v : ℂ × ℂ) :
    twoDimensionalAction (planeCharacter b) w v =
      pairScale (planeCharacter b w.complexPart) (if w.parity then v.swap else v) := by
  rw [twoDimensionalAction_apply, planeCharacter_neg_one, planeCharacter_star,
    Units.val_one, mul_one]
  cases w.parity <;> rfl

theorem plane_det (b : ℕ) (w : RealWeil) :
    LinearMap.det (twoDimensionalAction (planeCharacter b) w) =
      if w.parity then (-1 : ℂ) else 1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, plane_formula]
  cases w.parity <;> simp [pairScale]

variable [Fintype I]

/-- The sign of the determinant before normalizing the block. -/
def orientation (I : Type) [Fintype I] (s : ℤˣ) : ℤˣ := (-1) ^ Fintype.card I * s

theorem planes_det (k : I → ℕ) (w : RealWeil) :
    LinearMap.det (planes k w) = (if w.parity then (-1 : ℂ) else 1) ^ Fintype.card I := by
  let e := (Fintype.equivFin I).symm
  let L := LinearEquiv.funCongrLeft ℂ (ℂ × ℂ) e
  have h : L.toLinearMap ∘ₗ planes k w ∘ₗ L.symm.toLinearMap = planes (k ∘ e) w := by
    apply LinearMap.ext
    intro x
    funext i
    change twoDimensionalAction (planeCharacter (k (e i))) w (x (e.symm (e i))) = _
    rw [e.symm_apply_apply]; rfl
  rw [← LinearMap.det_conj _ L, h, planes, Correspondence.AssemblyDeterminant.det_piMap_fin]
  simp only [plane_det, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem block_det (k : I → ℕ) (s : ℤˣ) (w : RealWeil) :
    LinearMap.det (block k s w) = letter (orientation I s) w := by
  change LinearMap.det ((planes k w).prodMap (letter s w • (LinearMap.id : Module.End ℂ ℂ))) = _
  rw [LinearMap.det_prodMap, planes_det, LinearMap.det_smul, LinearMap.det_id]
  cases hw : w.parity <;> simp [orientation, letter_apply, hw]

theorem preserves (k : I → ℕ) (s : ℤˣ) (w : RealWeil) (c : ℂ) (x y : OddSpace I) :
    form c (block k s w x) (block k s w y) = form c x y := by
  have hs (a : ℂˣ) (p q : ℂ × ℂ) :
      (pairScale a p).1 * (pairScale a q).2 + (pairScale a p).2 * (pairScale a q).1 =
        p.1 * q.2 + p.2 * q.1 := by
    simp only [pairScale]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (a⁻¹).val, Units.mul_inv, Units.inv_mul, one_mul, one_mul]
  simp only [block_apply, EllipticInvolution.form, plane_formula, hs]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    cases w.parity <;> simp [add_comm]
  · linear_combination (2 * c * x.2 * y.2) * letter_sq s w

/-- The odd dimension allows normalization by the determinant itself. -/
def normalized (k : I → ℕ) (s : ℤˣ) : Representation ℂ RealWeil (OddSpace I) where
  toFun w := letter (orientation I s) w • block k s w
  map_one' := by rw [map_one, map_one, one_smul]
  map_mul' u v := by
    rw [map_mul, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem normalized_det (k : I → ℕ) (s : ℤˣ) (w : RealWeil) :
    LinearMap.det (normalized k s w) = 1 := by
  change LinearMap.det (letter (orientation I s) w • block k s w) = 1
  rw [LinearMap.det_smul, dimension, block_det, pow_succ, pow_mul, sq, letter_sq, one_pow,
    one_mul, letter_sq]

theorem normalized_form (k : I → ℕ) (s : ℤˣ) (w : RealWeil) (c : ℂ) (x y : OddSpace I) :
    form c (normalized k s w x) (normalized k s w y) = form c x y := by
  change form c (letter (orientation I s) w • block k s w x)
      (letter (orientation I s) w • block k s w y) = _
  rw [form_smul, form_comm, form_smul, smul_smul, letter_sq, one_smul, preserves, form_comm]

abbrev Proper (I : Type) [Fintype I] (s : ℤˣ) :=
  isometries (form (I := I) ((s : ℤ) : ℂ)) ⊓ LinearEquiv.det.ker

def parameter (k : I → ℕ) (s : ℤˣ) : RealWeil →* Proper I s where
  toFun w := by
    let g : OddSpace I ≃ₗ[ℂ] OddSpace I := LinearEquiv.ofLinearMap (normalized k s w) (normalized k s w⁻¹)
      (by change normalized k s w * normalized k s w⁻¹ = 1
          rw [← map_mul, mul_inv_cancel, map_one])
      (by change normalized k s w⁻¹ * normalized k s w = 1
          rw [← map_mul, inv_mul_cancel, map_one])
    refine ⟨g, ?_, ?_⟩
    · exact normalized_form k s w _
    · apply Units.ext
      rw [LinearEquiv.coe_det]
      exact normalized_det k s w
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact LinearMap.congr_fun (map_one (normalized k s)) x
  map_mul' v w := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact LinearMap.congr_fun (map_mul (normalized k s) v w) x

theorem parameter_cancel (k : I → ℕ) (s : ℤˣ) (w : RealWeil) (x : OddSpace I) :
    letter (orientation I s) w • (parameter k s w).val x = block k s w x := by
  change letter (orientation I s) w • (letter (orientation I s) w • block k s w x) = _
  rw [smul_smul, letter_sq, one_smul]

/-- The central twists multiply to the sign prescribed for the even space. -/
theorem product_orientation (r : PairSigns m) :
    orientation (Pos r) (r none) * orientation (NegIdx r) (-r none) = (-1 : ℤˣ) ^ (m+1) := by
  have h : Fintype.card (Pos r) + Fintype.card (NegIdx r) = m := EllipticConnected.rank r
  unfold orientation
  rw [mul_mul_mul_comm, ← pow_add, h, mul_neg, Int.units_mul_self, pow_succ]

/-- The two special orthogonal groups in eigenvector coordinates. -/
abbrev Factors (r : PairSigns m) := Proper (Pos r) (r none) × Proper (NegIdx r) (-r none)

abbrev Lift (r : PairSigns m) (χ : RealWeil →* ℤˣ) :=
  (Factors r × RealWeil) →* dual m ⋊[EvenOrthogonal.twist m χ] RealWeil

def coords (r : PairSigns m) := (torusPairs m).trans (decompose r)

variable {χ : RealWeil →* ℤˣ} {r : PairSigns m} {η : Lift r χ}

/-- A block map on complex points of the dual groups over the real Weil group. -/
def IsBlockMap (η : Lift r χ) : Prop :=
  Function.Injective η ∧ (∀ z, (η z).right = z.2) ∧
  ∀ z x, coords r ((standard m χ (η z)).val x) =
    (letter (orientation (Pos r) (r none)) z.2 • z.1.1.val (coords r x).1,
     letter (orientation (NegIdx r) (-r none)) z.2 • z.1.2.val (coords r x).2)

/-- The section into the product with trivial Weil action on both odd dual groups. -/
def sourceParameter (r : PairSigns m) (k : Fin m → ℕ) : RealWeil →* Factors r × RealWeil :=
  ((parameter (fun i : Pos r => k i.val) (r none)).prod
    (parameter (fun i : NegIdx r => k i.val) (-r none))).prod (MonoidHom.id _)

private theorem axis (s : ℤˣ) (w : RealWeil) (p : ℂ × ℂ) :
    let q := twoDimensionalAction (planeCharacter 0) w p
    (q.1 + ((s : ℤ) : ℂ) * q.2) / 2 = letter s w * ((p.1 + ((s : ℤ) : ℂ) * p.2) / 2) := by
  have hz : planeCharacter 0 w.complexPart = 1 := pow_zero _
  rw [plane_formula, hz]
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    cases hw : w.parity <;> simp [letter_apply, hw, pairScale] <;> ring

theorem split_parameter {k : Fin m → ℕ} {ρ : OrthogonalSection m χ}
    (h : IsWeightBasis ρ.toFull k (torusPairs m)) (r : PairSigns m) (w : RealWeil)
    (x : Space m ℂ) :
    coords r ((ρ.toFull w).val x) =
      (block (fun i : Pos r => k i.val) (r none) w (coords r x).1,
       block (fun i : NegIdx r => k i.val) (-r none) w (coords r x).2) := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) ?_) (Prod.ext (funext fun i => ?_) ?_)
  · exact h w x (some i.val)
  · let c : ℂ := (↑(r none) : ℤ)
    let q := torusPairs m x none
    let p := torusPairs m ((ρ.toFull w).val x) none
    change (p.1 + c * p.2) / 2 = letter (r none) w * ((q.1 + c * q.2) / 2)
    dsimp only [p]
    rw [h w x none]
    exact axis (r none) w q
  · exact h w x (some i.val)
  · let c : ℂ := (↑(r none) : ℤ)
    let q := torusPairs m x none
    let p := torusPairs m ((ρ.toFull w).val x) none
    change (p.1 - c * p.2) / 2 = letter (-r none) w * ((q.1 - c * q.2) / 2)
    dsimp only [p]
    rw [h w x none]
    simpa only [stableWeight, q, c, Units.val_neg, Int.cast_neg, neg_mul, ← sub_eq_add_neg] using axis (-r none) w q

/-- The two normalized odd parameters compose back to the given parameter in this basis. -/
theorem IsBlockMap.factor (hη : IsBlockMap η) {k : Fin m → ℕ} {ρ : OrthogonalSection m χ}
    (h : IsWeightBasis ρ.toFull k (torusPairs m)) :
    η.comp (sourceParameter r k) = ρ.val := by
  apply MonoidHom.ext
  intro w
  let z := sourceParameter r k w
  have he : standard m χ (η z) = ρ.toFull w := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply (coords r).injective
    rw [hη.2.2, split_parameter h]
    exact Prod.ext (parameter_cancel _ _ _ _) (parameter_cancel _ _ _ _)
  have hr : (η z).right = (ρ.val w).right :=
    (hη.2.1 z).trans (show (ρ.val w).right = w from DFunLike.congr_fun ρ.property w).symm
  refine SemidirectProduct.ext (Subtype.ext ?_) hr
  change (η z).left.val * component m (1 : ℂˣ) (χ (η z).right) =
    (ρ.val w).left.val * component m (1 : ℂˣ) (χ (ρ.val w).right) at he
  rw [hr] at he
  exact mul_right_cancel he

end EllipticBlockWeil

open EllipticBlockWeil

/-- Existence of the two-block embedding with the prescribed determinant corrections. -/
def RealEllipticBlockWeilStatement : Prop :=
  ∀ (m : ℕ) (r : PairSigns m) (χ : RealWeil →* ℤˣ), χ j = (-1 : ℤˣ) ^ (m+1) →
    ∃ η : EllipticBlockWeil.Lift r χ, IsBlockMap η

/-- For a parameter with an orthogonal torus basis the identity holds up to dual conjugacy. -/
theorem factor_blocks (hb : RealEllipticBlockWeilStatement) (ht : RealTorusLiftStatement)
    {m : ℕ} (r : PairSigns m) {χ : RealWeil →* ℤˣ} (hj : χ j = (-1 : ℤˣ) ^ (m+1))
    {k : Fin m → ℕ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i) {φ : OrthogonalSection m χ}
    (h : HasRealTorus φ.toFull k) :
    ∃ η : EllipticBlockWeil.Lift r χ, IsBlockMap η ∧ ∃ g : dual m, ∀ w,
      SemidirectProduct.inl g * φ.val w =
        η (sourceParameter r k w) * SemidirectProduct.inl g := by
  obtain ⟨η, hη⟩ := hb m r χ hj
  obtain ⟨f, hf, _⟩ := ht m χ hj
  obtain ⟨g, hg⟩ := hf.factor ha hp h
  refine ⟨η, hη, g, fun w => ?_⟩
  rw [hg, show η (sourceParameter r k w) = f (shiftedSection k w) from
    DFunLike.congr_fun (hη.factor (hf.weights ha hp)) w]

end Langlands.Endoscopy.Real
