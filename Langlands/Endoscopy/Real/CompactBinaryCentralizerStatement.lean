import Mathlib.Analysis.Complex.Polynomial.Basic
import Langlands.Endoscopy.Real.SplitBinaryCentralizerStatement
import Langlands.Endoscopy.Real.OrthogonalSectionProof

/-! # Nonsplit binary real parameters and the two centralizer signs -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil SemidirectProduct

namespace CompactBinary

theorem inversion (g : dual 0) : dualAction 0 (-1) g = g⁻¹ := by
  obtain ⟨e, he⟩ := binary ℂ 1 1 (by simp)
  obtain ⟨t, rfl⟩ := e.surjective g
  exact (he t).2.trans (map_inv e t)

theorem commute (x y : dual 0) : x * y = y * x := by
  obtain ⟨e, _⟩ := binary ℂ 1 1 (by simp)
  obtain ⟨s, rfl⟩ := e.surjective x
  obtain ⟨t, rfl⟩ := e.surjective y
  rw [← map_mul, mul_comm, map_mul]

theorem complex_square (z : ℂˣ) : ∃ y : ℂˣ, y * y = z := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) zero_lt_two
  have hy0 : y ≠ 0 := fun h => z.ne_zero (hy.symm.trans (by simp [h]))
  exact ⟨Units.mk0 y hy0, Units.ext (by simpa [sq] using hy)⟩

theorem dual_square (g : dual 0) : ∃ x : dual 0, x * x = g := by
  obtain ⟨e, _⟩ := binary ℂ 1 1 (by simp)
  obtain ⟨s, rfl⟩ := e.surjective g
  obtain ⟨t, rfl⟩ := complex_square s
  exact ⟨e t, (map_mul e t t).symm⟩

variable {χ : RealWeil →* ℤˣ} (φ : OrthogonalSection 0 χ)

theorem complex_sign (χ : RealWeil →* ℤˣ) (z : ComplexWeil) : χ (ofComplex z) = 1 := by
  obtain ⟨t, rfl⟩ := complex_square z
  rw [map_mul, map_mul]
  rcases Int.units_eq_one_or (χ (ofComplex t)) with h|h <;> simp [h]

theorem complex_action (χ : RealWeil →* ℤˣ) (z : ComplexWeil) (x : dual 0) :
    EvenOrthogonal.twist 0 χ (ofComplex z) x = x := by
  change dualAction 0 (χ (ofComplex z)) x = _
  rw [complex_sign, map_one]
  rfl

theorem mul_complex (z : ComplexWeil) (w : RealWeil) :
    (φ.val (ofComplex z * w)).left = (φ.val (ofComplex z)).left * (φ.val w).left := by
  have h : (φ.val (ofComplex z)).right = ofComplex z := DFunLike.congr_fun φ.property _
  rw [map_mul, mul_left, h, complex_action]

theorem cases_weil (w : RealWeil) :
    ∃ z : ComplexWeil, w = ofComplex z ∨ w = ofComplex z * j := by
  rcases w with ⟨z, _ | _⟩
  · exact ⟨z, Or.inl rfl⟩
  · refine ⟨z, Or.inr ?_⟩
    change ((z, true) : RealWeil) = (z * 1 * 1, true)
    simp

/-- Stability on the complex subgroup forces a quadratic character, hence the
trivial one. Conversely the value at `j` then gives an intertwiner. -/
theorem stable_iff (hj : χ j = -1) :
    φ.Stable ↔ ∀ z, (φ.val (ofComplex z)).left = 1 := by
  constructor
  · rintro ⟨h, hh⟩ z
    obtain ⟨t, rfl⟩ := complex_square z
    have H := hh (ofComplex t)
    rw [inversion, complex_action, commute h] at H
    rw [map_mul, mul_complex]
    exact (congrArg (· * (φ.val (ofComplex t)).left) (mul_right_cancel H).symm).trans (inv_mul_cancel _)
  · intro hz
    refine ⟨(φ.val j).left, fun w => ?_⟩
    obtain ⟨z, rfl | rfl⟩ := cases_weil w
    · rw [hz, map_one, complex_action, one_mul, mul_one]
    · change _ = _ * dualAction 0 (χ (ofComplex z * j)) _
      rw [mul_complex, hz, one_mul, map_mul, complex_sign, one_mul, hj]

/-- With a square root of the inverse value at `j`, the section is conjugate
in the L-group to its canonical splitting. -/
theorem normalize (hj : χ j = -1) (hs : φ.Stable) :
    ∃ h : dual 0, ∀ w, inl h * φ.val w = inr w * inl h := by
  obtain ⟨h, hh⟩ := dual_square (φ.val j).left⁻¹
  have hz := (stable_iff φ hj).mp hs
  refine ⟨h, fun w => ?_⟩
  have hw : (φ.val w).right = w := DFunLike.congr_fun φ.property _
  refine SemidirectProduct.ext ?_ (by simp [hw])
  change h * (EvenOrthogonal.twist 0 χ 1) (φ.val w).left = 1 * EvenOrthogonal.twist 0 χ w h
  rw [map_one, MulAut.one_apply, one_mul]
  obtain ⟨z, rfl | rfl⟩ := cases_weil w
  · rw [hz, complex_action, mul_one]
  · change _ = dualAction 0 (χ (ofComplex z * j)) h
    rw [mul_complex, hz, one_mul, map_mul, complex_sign, one_mul, hj, inversion]
    apply mul_left_cancel (a := h)
    rw [← mul_assoc, hh, inv_mul_cancel, mul_inv_cancel]

/-- The special centralizer consists of the two-torsion, regardless of stability. -/
theorem centralizer_iff (hj : χ j = -1) (x : dual 0) : x ∈ φ.dualCentralizer ↔ x ^ 2 = 1 := by
  rw [(orthogonalSection 0 χ).2 φ |>.1]
  have h : assemble 0 (1 : ℂˣ) ⟨x, 1⟩ = x.val := by
    change x.val * component 0 (1 : ℂˣ) 1 = _
    rw [map_one, mul_one]
  change x.val ∈ fullParameterCentralizer φ.toFull ↔ _
  rw [← h]
  refine Iff.trans (((orthogonalSection 0 χ).2 φ).2.2.1 ⟨x, 1⟩) ?_
  change (∀ w, x * dualAction 0 1 (φ.val w).left = (φ.val w).left * dualAction 0 (χ w) x) ↔ _
  simp only [map_one, MulAut.one_apply, commute x (φ.val _).left, mul_right_inj]
  constructor
  · intro h
    have e := h j
    rw [hj, inversion] at e
    exact (show x ^ 2 = x * x from sq x).trans ((congrArg (· * x) e).trans (inv_mul_cancel _))
  · intro h w
    rcases Int.units_eq_one_or (χ w) with hw|hw
    · rw [hw, map_one]; rfl
    · rw [hw, inversion]
      exact (inv_eq_of_mul_eq_one_right (by rw [← sq, h])).symm

theorem canonical (h : dual 0)
    (hh : ∀ w, inl h * φ.val w = inr w * inl h) (w : RealWeil) :
    h.val * φ.toFull w = component 0 (1 : ℂˣ) (χ w) * h.val := by
  have H := congrArg (standard 0 χ) (hh w)
  rw [map_mul, map_mul] at H
  have hl : standard 0 χ (inl h) = h.val := by
    change h.val * component 0 (1 : ℂˣ) (χ 1) = _
    rw [map_one, map_one, mul_one]
  have hr : standard 0 χ (inr w) = component 0 (1 : ℂˣ) (χ w) := by
    change 1 * component 0 (1 : ℂˣ) (χ w) = _
    rw [one_mul]
  rw [hl, hr] at H
  exact H

open Packet Multiplicative

/-- The trivial line and the nontrivial discriminant line are distinct. -/
def family : GoodFamily Bool where
  dim _ := 1
  pos _ := Nat.zero_lt_one
  iso := ⊥
  dim_eq _ := rfl

theorem even : family.det (z Bool) = 0 := binary_even

/-- For two distinct lines the diagonal sign alone kills the determinant kernel. -/
theorem component_bijective : Function.Bijective (evenProjection family even) := by
  have hk : Function.Injective (family.evenDet even) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := family.centralRelations.mkQ_surjective y
    change binaryFamily.det x = 0 at hy
    rw [binary_det] at hy
    have hxy : x false = x true := by
      apply add_left_cancel (a := x true)
      rw [hy, CharTwo.add_self_eq_zero]
    have he : x = x true • z Bool := by
      funext i
      cases i <;> simp [Packet.z, hxy]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, he]
    exact (le_sup_right : Submodule.span (ZMod 2) {z Bool} ≤ family.centralRelations)
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  exact ⟨fun _ _ h => congrArg ofAdd (hk (congrArg toAdd h)), fun a => by
    obtain ⟨x, hx⟩ := ((evenComparison family even).2.mpr ⟨true, odd_one⟩) a.toAdd
    exact ⟨ofAdd x, congrArg ofAdd hx⟩⟩

/-- The determinant in the full quotient, in multiplicative notation. -/
def determinant : Multiplicative (family.OEven even) ≃* Multiplicative (ZMod 2) :=
  MulEquiv.ofBijective _ component_bijective

theorem connected_label : Subsingleton (family.SOEven even) := by
  obtain ⟨e, _⟩ := (evenComparison family even).1
  refine ⟨fun x y => e.injective (Subtype.ext ?_)⟩
  apply (show Function.Injective (family.evenDet even) from
    fun a b h => congrArg toAdd (component_bijective.1 (a₁ := ofAdd a) (a₂ := ofAdd b)
      (congrArg ofAdd h)))
  exact (e x).property.trans (e y).property.symm

def projection : fullParameterCentralizer φ.toFull →* Multiplicative (family.OEven even) :=
  determinant.symm.toMonoidHom.comp (binarySigns.symm.toMonoidHom.comp (parameterComponent φ.toFull))

theorem projection_det (s : fullParameterCentralizer φ.toFull) :
    binarySigns (determinant (projection φ s)) = parameterComponent φ.toFull s := by
  change binarySigns (determinant (determinant.symm (binarySigns.symm _))) = _
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

end CompactBinary

/-- In the normalized basis, the full centralizer acts by scalar sign and
reflection. Its quotient by the scalar signs is the determinant quotient. -/
def CompactBinaryCentralizerStatement : Prop :=
  ∀ {χ : RealWeil →* ℤˣ}, χ j = -1 → ∀ φ : OrthogonalSection 0 χ,
    ∀ h : dual 0, (∀ w, inl h * φ.val w = inr w * inl h) →
    ∃ e : ℤˣ × ℤˣ ≃* fullParameterCentralizer φ.toFull, ∀ s,
      parameterComponent φ.toFull (e s) = s.2 ∧
      ∀ v, h.val.val ((e s).val.val v) =
        ((s.1 : ℤ) : ℂ) • (component 0 (1 : ℂˣ) s.2).val (h.val.val v)

open CompactBinary

theorem CompactBinaryCentralizerStatement.quotient (hc : CompactBinaryCentralizerStatement)
    {χ : RealWeil →* ℤˣ} (hj : χ j = -1) (φ : OrthogonalSection 0 χ) (hs : φ.Stable) :
    Function.Surjective (projection φ) ∧
      ∀ s : fullParameterCentralizer φ.toFull, projection φ s = 1 ↔
        ∃ a : ℤˣ, ∀ v, s.val.val v = ((a : ℤ) : ℂ) • v := by
  obtain ⟨h, hh⟩ := normalize φ hj hs
  obtain ⟨e, he⟩ := hc hj φ h hh
  have hp (s : ℤˣ × ℤˣ) : binarySigns (determinant (projection φ (e s))) = s.2 :=
    (projection_det φ (e s)).trans (he s).1
  have h1 (a : ℤˣ) (v : Space 0 ℂ) :
      (e (a, 1)).val.val v = ((a : ℤ) : ℂ) • v := by
    apply h.val.val.injective
    rw [(he (a, 1)).2, map_smul]
    change _ • (component 0 (1 : ℂˣ) 1).val _ = _
    rw [map_one]
    rfl
  constructor
  · exact fun x => ⟨e (1, binarySigns (determinant x)),
      determinant.injective (binarySigns.injective (hp _))⟩
  intro s
  constructor
  · intro hq
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective s
    have hb : b = 1 := (hp (a, b)).symm.trans (by rw [hq, map_one, map_one])
    subst b
    exact ⟨a, h1 a⟩
  · rintro ⟨a, ha⟩
    have heq : s = e (a, 1) := by
      apply Subtype.ext
      apply Subtype.ext
      exact LinearEquiv.ext fun v => (ha v).trans (h1 a v).symm
    rw [heq]
    apply determinant.injective
    apply binarySigns.injective
    rw [hp, map_one, map_one]

end Langlands.Endoscopy.Real
