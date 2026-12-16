import Langlands.Endoscopy.Real.CompactBinaryCentralizerStatement

/-! # The dual cohomology class of compact binary endoscopy -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil SemidirectProduct

namespace CompactBinary.Dual

/-- The Weil action on the complex dual of the norm-one torus. -/
def act : RealWeil →* MulAut ℂˣ where
  toFun w := if w.parity then MulEquiv.inv _ else 1
  map_one' := rfl
  map_mul' w u := by
    ext x
    cases hw : w.parity <;> cases hu : u.parity <;> simp [parity_mul, hw, hu]

theorem act_apply (w : RealWeil) (x : ℂˣ) : act w x = if w.parity then x⁻¹ else x := by
  change (if w.parity then MulEquiv.inv _ else (1 : MulAut ℂˣ)) x = _
  split <;> rfl

/-- The first entry is the inverse discrepancy cocycle. The differential is squaring. -/
def cycles : Subgroup ((RealWeil → ℂˣ) × ℂˣ) where
  carrier := {p | (∀ w v, p.1 (w * v) = p.1 w * act w (p.1 v)) ∧
    ∀ w, p.1 w ^ 2 * p.2 = act w p.2}
  one_mem' := by simp
  mul_mem' := by
    intro p q hp hq
    constructor
    · intro w v
      change p.1 (w * v) * q.1 (w * v) = p.1 w * q.1 w * act w (p.1 v * q.1 v)
      rw [hp.1, hq.1, map_mul, mul_mul_mul_comm]
    · intro w
      change (p.1 w * q.1 w) ^ 2 * (p.2 * q.2) = act w (p.2 * q.2)
      rw [mul_pow, mul_mul_mul_comm, hp.2, hq.2, map_mul]
  inv_mem' := by
    intro p hp
    constructor
    · intro w v
      change (p.1 (w * v))⁻¹ = (p.1 w)⁻¹ * act w (p.1 v)⁻¹
      rw [hp.1, map_inv, mul_inv]
    · intro w
      change (p.1 w)⁻¹ ^ 2 * p.2⁻¹ = act w p.2⁻¹
      rw [inv_pow, ← mul_inv, hp.2, map_inv]

/-- The change of splitting by a dual element. -/
def boundary : ℂˣ →* cycles where
  toFun g := ⟨(fun w => act w g / g, g ^ 2), by
    constructor
    · intro w v
      change act (w * v) g / g = act w g / g * act w (act v g / g)
      rw [map_mul, MulAut.mul_apply, map_div, mul_comm, div_mul_div_cancel]
    · intro w
      change (act w g / g) ^ 2 * g ^ 2 = act w (g ^ 2)
      rw [div_pow, div_mul_cancel, map_pow]⟩
  map_one' := Subtype.ext (Prod.ext (by funext w; simp) (by simp))
  map_mul' x y := Subtype.ext (Prod.ext (by funext w; simp [div_mul_div_comm]) (mul_pow x y 2))

abbrev H1 := cycles ⧸ boundary.range

def classOf : cycles →* H1 := QuotientGroup.mk' _

theorem classOf_eq (p q : cycles) : classOf p = classOf q ↔ ∃ g, boundary g = p / q :=
  QuotientGroup.eq_iff_div_mem

theorem complex_trivial (p : cycles) (z : ComplexWeil) : p.val.1 (ofComplex z) = 1 := by
  obtain ⟨y, rfl⟩ := complex_square z
  have h : p.val.1 (ofComplex y) ^ 2 * p.val.2 = p.val.2 := p.property.2 (ofComplex y)
  rw [map_mul, p.property.1]
  change p.val.1 (ofComplex y) * p.val.1 (ofComplex y) = 1
  rw [← sq, ← mul_left_inj p.val.2, h, one_mul]

theorem cocycle_eq (p : cycles) (w : RealWeil) :
    p.val.1 w = if w.parity then p.val.1 j else 1 := by
  obtain ⟨z, rfl | rfl⟩ := cases_weil w
  · exact complex_trivial p z
  · rw [p.property.1, complex_trivial, one_mul]
    rfl

theorem continuous_cocycle (p : cycles) : Continuous p.val.1 :=
  ((continuous_of_discreteTopology (f := fun b : Bool => if b then p.val.1 j else 1)).comp
    continuous_parity).congr fun w => (cocycle_eq p w).symm

/-- The fixed group of the outer automorphism. -/
abbrev fixed := (powMonoidHom 2 : ℂˣ →* ℂˣ).ker

theorem mem_fixed_iff (x : ℂˣ) : x ∈ fixed ↔ x = 1 ∨ x = -1 := by
  change x ^ 2 = 1 ↔ _
  simp only [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, Units.val_neg, sq_eq_one_iff]

theorem fixed_component : connectedComponent (1 : fixed) = {1} := by
  have hf : (fixed : Set ℂˣ) = {1, -1} := Set.ext mem_fixed_iff
  have : Finite fixed := (show (fixed : Set ℂˣ).Finite by rw [hf]; simp).to_subtype
  have : DiscreteTopology fixed :=
    DiscreteTopology.of_finite_of_isClosed_singleton fun _ => isClosed_singleton
  exact connectedComponent_eq_singleton _

/-- Normalize the discrepancy at `j` to one and record the new second coordinate. -/
def value : cycles →* fixed where
  toFun p := ⟨p.val.1 j * p.val.2, by
    have h : p.val.1 j ^ 2 * p.val.2 = p.val.2⁻¹ := p.property.2 j
    change (p.val.1 j * p.val.2) ^ 2 = 1
    rw [mul_pow, sq p.val.2, ← mul_assoc, h, inv_mul_cancel]⟩
  map_one' := Subtype.ext (one_mul _)
  map_mul' _ _ := Subtype.ext (mul_mul_mul_comm _ _ _ _)

def sign : H1 →* fixed := QuotientGroup.lift _ value (by
  rintro _ ⟨g, rfl⟩
  apply Subtype.ext
  change g⁻¹ / g * g ^ 2 = 1
  rw [sq, ← mul_assoc, div_mul_cancel, inv_mul_cancel])

theorem sign_classOf (p : cycles) : (sign (classOf p)).val = p.val.1 j * p.val.2 := rfl

variable {χ : RealWeil →* ℤˣ} (hj : χ j = -1) (e : ℂˣ ≃* dual 0)

include hj in
theorem act_chart (w : RealWeil) (x : dual 0) :
    e.symm (EvenOrthogonal.twist 0 χ w x) = act w (e.symm x) := by
  obtain ⟨z, rfl | rfl⟩ := cases_weil w
  · rw [complex_action]; rfl
  · change e.symm (dualAction 0 (χ (ofComplex z * j)) x) = (e.symm x)⁻¹
    rw [map_mul, complex_sign, one_mul, hj, inversion, map_inv]

variable (φ : OrthogonalSection 0 χ)

/-- The outer fibre written in the split coordinates of the disconnected dual. -/
abbrev Outer (φ : OrthogonalSection 0 χ) := {s : dual 0 // φ.Intertwines φ s (-1)}

/-- An outer element of the full centralizer determines a unique such coordinate. -/
theorem outer_exists (s : fullParameterCentralizer φ.toFull)
    (hs : parameterComponent φ.toFull s = -1) :
    ∃! t : Outer φ, assemble 0 (1 : ℂˣ) ⟨t.val, -1⟩ = s.val := by
  let E := MulEquiv.ofBijective (assemble 0 (1 : ℂˣ)) (assemble_bijective 0 (1 : ℂˣ))
  have he : assemble 0 (1 : ℂˣ) ⟨(E.symm s.val).left, -1⟩ = s.val := by
    change (E.symm s.val).right = -1 at hs
    rw [← hs]
    exact E.apply_symm_apply _
  have h := (((orthogonalSection 0 χ).2 φ).2.2.1 ⟨(E.symm s.val).left, -1⟩).mp
    (he.symm ▸ s.property)
  refine ⟨⟨_, h⟩, he, fun y hy => ?_⟩
  exact Subtype.ext (congrArg SemidirectProduct.left
    ((assemble_bijective 0 (1 : ℂˣ)).injective (hy.trans he.symm)))

/-- In the splitting of the torus L-group, the discrepancy is the left coordinate. -/
def discrepancy (w : RealWeil) := e.symm (φ.val w).left

include hj in
theorem discrepancy_mul (w v : RealWeil) :
    discrepancy e φ (w * v) = discrepancy e φ w * act w (discrepancy e φ v) := by
  have hw : (φ.val w).right = w := DFunLike.congr_fun φ.property _
  unfold discrepancy
  rw [map_mul, mul_left, hw, map_mul, act_chart hj]

/-- The dual cycle of (4.10.1), with the inverse of the discrepancy. -/
def spectralCycle (hj : χ j = -1) (s : Outer φ) : cycles :=
  ⟨(fun w => (discrepancy e φ w)⁻¹, e.symm s.val), by
    constructor
    · intro w v
      change (discrepancy e φ (w * v))⁻¹ = _
      simp only [discrepancy_mul hj, mul_inv, map_inv]
    · intro w
      have h := congrArg e.symm (s.property w)
      rw [inversion, map_mul, map_inv, map_mul, act_chart hj] at h
      change (discrepancy e φ w)⁻¹ ^ 2 * e.symm s.val = act w (e.symm s.val)
      change e.symm s.val * (discrepancy e φ w)⁻¹ = discrepancy e φ w * act w (e.symm s.val) at h
      rw [sq, mul_assoc, mul_comm _ (e.symm s.val), h, inv_mul_cancel_left]⟩

/-- The absolute dual invariant attached to the outer fibre. -/
def aZero (hj : χ j = -1) (s : Outer φ) : H1 := classOf (spectralCycle e φ hj s)

theorem aZero_sign (s : Outer φ) :
    (sign (aZero e φ hj s)).val = (discrepancy e φ j)⁻¹ * e.symm s.val := rfl

end CompactBinary.Dual

open CompactBinary.Dual

/-- Both the normalized sign and the spectral construction give bijections.
The sign is the connected coordinate of the conjugated outer element. -/
def CompactBinaryDualStatement : Prop :=
  Function.Bijective sign ∧
  ∀ {χ : RealWeil →* ℤˣ} (hj : χ j = -1) (e : ℂˣ ≃* dual 0)
    (φ : OrthogonalSection 0 χ), φ.Stable →
    Function.Bijective (aZero e φ hj) ∧
    ∀ h : dual 0, (∀ w, inl h * φ.val w = inr w * inl h) →
    ∀ s : Outer φ, e (sign (aZero e φ hj s)).val = h * s.val * dualAction 0 (-1) h⁻¹

end Langlands.Endoscopy.Real
