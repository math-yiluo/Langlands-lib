import Langlands.Endoscopy.Classification.BinaryReductionProof
import Langlands.Analysis.Local.QuotientCosetVolume
import Langlands.Group.GL.TorusConjugateIntegralGeneration

/-! # Twisted centralizers and compact cosets for the binary transfer -/

noncomputable section
namespace Langlands.Endoscopy.Classification.BinaryGL
open MeasureTheory GeneralLinear QuotientIntegration TraceFormula BaseChange.TwistedVanDijk
open scoped Langlands.PadicField.CanonicalLocalField
universe u

variable {E : Type u} [Field E]

theorem twisted_eq (x g : GeneralLinear 2 E) :
    x⁻¹ * g * theta x = scalar (determinant x)⁻¹ * (x⁻¹ * g * x) := by
  rw [theta_apply, ← mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute, mul_assoc]

theorem trace_twisted (x g : GeneralLinear 2 E) :
    (x⁻¹ * g * theta x).val.trace = ((determinant x)⁻¹ : Eˣ).val * g.val.trace := by
  rw [twisted_eq, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.trace_smul, smul_eq_mul]
  exact congrArg _ (Matrix.trace_units_conj' x g.val)

theorem trace_delta (s : Eˣ) : (delta s).val.trace = s.val + 1 := by
  simp [delta, Fin.sum_univ_two]

theorem centralizer_commutes (s : Eˣ) (hs : s ^ 2 ≠ 1)
    (x : twistedCentralizer theta (delta s)) : x.val * delta s = delta s * x.val := by
  have h : x.val⁻¹ * delta s * theta x.val = delta s := x.property
  have ht := trace_twisted x.val (delta s)
  rw [h, trace_delta] at ht
  have hn : s.val + 1 ≠ 0 := by
    intro he
    apply hs
    apply Units.ext
    rw [sq, Units.val_mul, ← sq, eq_neg_of_add_eq_zero_left he, neg_sq, one_pow, Units.val_one]
  have hd : (determinant x.val)⁻¹ = 1 := by
    apply Units.ext
    apply mul_right_cancel₀ hn
    rw [Units.val_one, one_mul, ← ht]
  rw [theta_apply, hd, map_one, one_mul, mul_assoc, inv_mul_eq_iff_eq_mul] at h
  exact h.symm

theorem norm_one_mem (s a : Eˣ) :
    Iwasawa.diagonalUnits ![a, a⁻¹] ∈ twistedCentralizer theta (delta s) := by
  rw [mem_twistedCentralizer, theta_apply]
  have h : determinant (Iwasawa.diagonalUnits ![a, a⁻¹]) = 1 := by
    simp [determinant, Iwasawa.det_diagonalUnits, Fin.prod_univ_two]
  rw [h, inv_one, map_one, one_mul, mul_assoc, inv_mul_eq_iff_eq_mul]
  unfold delta
  rw [← map_mul, ← map_mul, mul_comm]

/-- Representatives for the two compact cosets used at a regular parameter. -/
def secondDiag (r : Eˣ) : GeneralLinear 2 E := Iwasawa.diagonalUnits ![1, r]

theorem secondDiag_eq (s : Eˣ) : secondDiag s = scalar s * (delta s)⁻¹ := by
  apply Units.ext
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul, delta, ← map_inv, Iwasawa.diagonalUnits_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [secondDiag]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
attribute [local instance] glMeas glBorel quotientMeas
local instance quotientBorel (S : Subgroup (GeneralLinear 2 F.Carrier)) :
    BorelSpace (LeftQuotient S) := ⟨rfl⟩

theorem compact_image_volume {H : LocalGroup.{u}} {D : Chart F H}
    {μ : Measure (GeneralLinear 2 F.Carrier)} [μ.IsHaarMeasure] (Q : Orbits F D μ)
    (s : F.Carrierˣ) (hs : s ^ 2 ≠ 1) (r : F.Carrierˣ) (hr : r = 1 ∨ r = s) :
    (D.volume F).toReal * (Q.measure s hs).quotient.real
      (cosetImage (twistedCentralizer theta (delta s)) (integralGL F.Carrier 2) (secondDiag r)) =
      μ.real (integralGL F.Carrier 2 : Set (GeneralLinear 2 F.Carrier)) := by
  have hcomm (x : twistedCentralizer theta (delta s)) :
      x.val * secondDiag r = secondDiag r * x.val := by
    rcases hr with rfl | rfl
    · simp [secondDiag, show (![1, 1] : Fin 2 → F.Carrierˣ) = 1 by ext i; fin_cases i <;> rfl]
    · rw [secondDiag_eq, ← mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute, mul_assoc,
        Commute.inv_right (show Commute x.val (delta _) from centralizer_commutes _ hs x), mul_assoc]
  have he : conjugateIntersection (twistedCentralizer theta (delta s)) (integralGL F.Carrier 2)
      (secondDiag r) = {x | x.val ∈ integralGL F.Carrier 2} := by
    ext x
    simp only [conjugateIntersection, Set.mem_ofPred_eq, mul_assoc, hcomm, inv_mul_cancel_left]
  have hv := measureReal_conjugateIntersection_mul_cosetImage _ μ _ (Q.measure s hs).compatible
    (isOpen_integralGL (E := F.Carrier) 2) (isCompact_integralGL 2) (secondDiag r)
  rw [he, measureReal_def, Q.volume] at hv
  refine hv.trans ?_
  exact congrArg ENNReal.toReal (measure_preimage_mul μ (secondDiag r)⁻¹ (integralGL F.Carrier 2))

/-- The upper triangular coordinates, with the actual upper right entry. -/
def upper (a b : Eˣ) (w : E) : GeneralLinear 2 E :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a.val, w; 0, b.val]
    (by simp [Matrix.det_fin_two])

@[simp] theorem upper_val (a b : Eˣ) (w : E) :
    (upper a b w).val = !![a.val, w; 0, b.val] := rfl

@[simp] theorem det_upper (a b : Eˣ) (w : E) :
    determinant (upper a b w) = a * b := by
  apply Units.ext
  change (upper a b w).val.det = _
  simp [Matrix.det_fin_two]

theorem secondDiag_upper (r : Eˣ) : secondDiag r = upper 1 r 0 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [secondDiag]

theorem twist_upper (s d : Eˣ) (w : E) :
    (upper 1 d w)⁻¹ * delta s * theta (upper 1 d w) =
      upper (s / d) d⁻¹ (((s / d).val - (d⁻¹).val) * w) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, theta_apply, det_upper, one_mul]
  apply Units.ext
  simp only [delta, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul, upper_val, Iwasawa.diagonalUnits_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
  ring

variable [ValuativeRel E]
local notation "ν" => ValuativeRel.valuation E

theorem orbit_form (s : Eˣ) (x : GeneralLinear 2 E) :
    ∃ (c : twistedCentralizer theta (delta s)) (d : Eˣ) (w : E) (k : GeneralLinear 2 E),
      k ∈ integralGL E 2 ∧ c.val * x = upper 1 d w * k := by
  obtain ⟨g, hg, k, hk, rfl⟩ := exists_parabolic_mul_integralGL (BlockShape.singletons 2) x
  rw [BlockShape.singletons_mem_parabolic_iff] at hg
  have h10 : g.val 1 0 = 0 := hg (show (0 : Fin 2) < 1 by decide)
  have hdet : (determinant g).val = g.val 0 0 * g.val 1 1 := by
    change g.val.det = _
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero]
  have hn : g.val 0 0 ≠ 0 := by
    intro h
    exact (determinant g).ne_zero (by rw [hdet, h, zero_mul])
  let a := Units.mk0 (g.val 0 0) hn
  refine ⟨⟨_, norm_one_mem s a⁻¹⟩, determinant g, (a⁻¹).val * g.val 0 1, k, hk, ?_⟩
  rw [← mul_assoc]
  apply congrArg (· * k)
  apply Units.ext
  change (Iwasawa.diagonalUnits ![a⁻¹, a⁻¹⁻¹] * g).val = _
  rw [Units.val_mul, Iwasawa.diagonalUnits_val, upper_val, inv_inv, hdet]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_mul, a, hn, h10]

theorem upper_one_integral (b : Eˣ) (w : E) (hb : ν b.val = 1) (hw : ν w ≤ 1) :
    upper 1 b w ∈ integralGL E 2 := by
  rw [GeneralLinearGroup.mem_integralSubgroup, ← Conductor.mem_integralSubgroup (ν).integer 1]
  apply TorusConjugateIntegral.mem_integralSubgroup_of_det ν
  · intro i j
    change (upper 1 b w).val i j ∈ (ν).integer
    fin_cases i <;> fin_cases j <;> simp [Valuation.mem_integer_iff, hw, hb]
  · simp [Matrix.det_fin_two, hb]

theorem upper_coset (r d : Eˣ) (w : E) (hd : ν (r / d).val = 1) (hw : ν w ≤ 1) :
    (secondDiag r)⁻¹ * upper 1 d w ∈ integralGL E 2 := by
  have hr : ν (d / r).val = 1 := by
    rw [← inv_div, Units.val_inv_eq_inv_val, map_inv₀, hd, inv_one]
  have he : (secondDiag r)⁻¹ * upper 1 d w = upper 1 (d / r) w := by
    rw [inv_mul_eq_iff_eq_mul, secondDiag_upper]
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_div_cancel₀]
  rw [he]
  exact upper_one_integral _ w hr hw

open scoped Classical

/-- The values on the upper triangular group that both integrals use. -/
def TriangularValues (P : Set Eˣ) (z : ℂ) (f : GeneralLinear 2 E → ℂ) : Prop :=
  ∀ a b w, f (upper a b w) = if ν w ≤ 1 ∧
      ((ν b.val = 1 ∧ a / b ∈ P) ∨ (ν a.val = 1 ∧ b / a ∈ P)) then z else 0

/-- Invariance by twisted conjugation under the maximal compact. -/
def CompactInvariant (f : GeneralLinear 2 E → ℂ) : Prop :=
  ∀ k ∈ integralGL E 2, ∀ y, f (k⁻¹ * y * theta k) = f y

theorem diff_unit {P : Set Eˣ} (hp : ∀ s ∈ P, ν s.val < 1) {a b : Eˣ}
    (h : (ν b.val = 1 ∧ a / b ∈ P) ∨ (ν a.val = 1 ∧ b / a ∈ P)) :
    ν (a.val - b.val) = 1 := by
  rcases h with ⟨hb, h⟩ | ⟨ha, h⟩
  · have hl := hp _ h
    rw [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hb, inv_one, mul_one] at hl
    exact ((ν).map_sub_eq_of_lt_right (hl.trans_eq hb.symm)).trans hb
  · have hl := hp _ h
    rw [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, ha, inv_one, mul_one] at hl
    exact ((ν).map_sub_eq_of_lt_left (hl.trans_eq ha.symm)).trans ha

theorem orbit_support {P : Set Eˣ} {z : ℂ} {f : GeneralLinear 2 E → ℂ}
    (hp : ∀ s ∈ P, ν s.val < 1) (hf : TriangularValues P z f) (hi : CompactInvariant f)
    (s : Eˣ) (x : GeneralLinear 2 E) (hx : f (x⁻¹ * delta s * theta x) ≠ 0) :
    (s ∈ P ∧ Quotient.mk _ x ∈ cosetImage (twistedCentralizer theta (delta s))
      (integralGL E 2) (secondDiag 1)) ∨
    (s⁻¹ ∈ P ∧ Quotient.mk _ x ∈ cosetImage (twistedCentralizer theta (delta s))
      (integralGL E 2) (secondDiag s)) := by
  obtain ⟨c,d,w,k,hk,he⟩ := orbit_form s x
  rw [← twistedConj_left_mul theta (delta s) c x, he,
    show (upper 1 d w * k)⁻¹ * delta s * theta (upper 1 d w * k) =
      k⁻¹ * ((upper 1 d w)⁻¹ * delta s * theta (upper 1 d w)) * theta k by
        simp [mul_assoc], hi k hk, twist_upper, hf] at hx
  obtain ⟨hw,hor⟩ := of_not_not (fun hn => hx (ite_eq_right hn))
  rw [map_mul, diff_unit hp hor, one_mul] at hw
  have hm (r : Eˣ) (hr : ν (r / d).val = 1) : Quotient.mk _ x ∈
      cosetImage (twistedCentralizer theta (delta s)) (integralGL E 2) (secondDiag r) := by
    refine (mem_cosetImage_iff _ _ _).2 ⟨c, ?_⟩
    rw [he, ← mul_assoc]
    exact mul_mem (upper_coset r d w hr hw) hk
  rcases hor with ⟨hd,hs⟩ | ⟨hd,hs⟩
  · exact Or.inl ⟨by simpa using hs, hm 1 (by rwa [one_div])⟩
  · exact Or.inr ⟨by simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hs, hm s hd⟩

theorem orbit_value_on_coset {P : Set Eˣ} {z : ℂ} {f : GeneralLinear 2 E → ℂ}
    (hf : TriangularValues P z f) (hi : CompactInvariant f) (s r : Eˣ)
    (hr : (r = 1 ∧ s ∈ P) ∨ (r = s ∧ s⁻¹ ∈ P)) (x : GeneralLinear 2 E)
    (hx : Quotient.mk _ x ∈ cosetImage (twistedCentralizer theta (delta s))
      (integralGL E 2) (secondDiag r)) : f (x⁻¹ * delta s * theta x) = z := by
  obtain ⟨c,hc⟩ := (mem_cosetImage_iff _ _ _).1 hx
  let k := (secondDiag r)⁻¹ * (c.val * x)
  have he : c.val * x = secondDiag r * k := (mul_inv_cancel_left _ _).symm
  rw [← twistedConj_left_mul theta (delta s) c x, he,
    show (secondDiag r * k)⁻¹ * delta s * theta (secondDiag r * k) =
      k⁻¹ * ((secondDiag r)⁻¹ * delta s * theta (secondDiag r)) * theta k by
        simp [mul_assoc], hi k hc, secondDiag_upper, twist_upper, hf]
  apply ite_eq_left
  rcases hr with ⟨rfl,hs⟩ | ⟨rfl,hs⟩ <;> simp [hs]

theorem small_disjoint {P : Set Eˣ} (hp : ∀ s ∈ P, ν s.val < 1) {s : Eˣ} (hs : s ∈ P) :
    s⁻¹ ∉ P := by
  intro hi
  have hl := (mul_le_of_le_one_right zero_le (hp _ hi).le).trans_lt (hp s hs)
  rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one] at hl
  exact lt_irrefl _ hl

theorem orbit_indicator {P : Set Eˣ} {z : ℂ} {f : GeneralLinear 2 E → ℂ}
    (hp : ∀ s ∈ P, ν s.val < 1) (hf : TriangularValues P z f) (hi : CompactInvariant f)
    (s : Eˣ) :
    twistedOrbitFunction theta (delta s) f =
      (cosetImage (twistedCentralizer theta (delta s)) (integralGL E 2)
        (secondDiag (if s ∈ P then 1 else s))).indicator
          (fun _ => if s ∈ P ∨ s⁻¹ ∈ P then z else 0) := by
  funext q
  induction q using Quotient.inductionOn with | _ x =>
  rw [twistedOrbitFunction_mk]
  by_cases h : s ∈ P ∨ s⁻¹ ∈ P
  · rw [ite_eq_left h]
    by_cases hx : Quotient.mk _ x ∈ cosetImage (twistedCentralizer theta (delta s))
        (integralGL E 2) (secondDiag (if s ∈ P then 1 else s))
    · rw [Set.indicator_of_mem hx]
      refine orbit_value_on_coset hf hi s _ ?_ x hx
      split <;> tauto
    · rw [Set.indicator_of_notMem hx]
      by_contra hn
      apply hx
      rcases orbit_support hp hf hi s x hn with ⟨hs,hx'⟩ | ⟨hs,hx'⟩
      · rwa [ite_eq_left hs]
      · rwa [ite_eq_right (show s ∉ P from fun h' => small_disjoint hp h' hs)]
  · rw [ite_eq_right h]
    simp only [Set.indicator_apply, ite_self]
    by_contra hn
    exact h ((orbit_support hp hf hi s x hn).imp And.left And.left)

/-- The compatible centralizer volume clears the denominator of the orbital integral. -/
theorem orbit_integral {H : LocalGroup.{u}} {D : Chart F H}
    {μ : Measure (GeneralLinear 2 F.Carrier)} [μ.IsHaarMeasure] (Q : Orbits F D μ)
    {P : Set F.Carrierˣ} {z : ℂ} {f : GeneralLinear 2 F.Carrier → ℂ}
    (hp : ∀ s ∈ P, ValuativeRel.valuation F.Carrier s.val < 1)
    (hf : TriangularValues P z f) (hi : CompactInvariant f)
    (s : F.Carrierˣ) (hs : s ^ 2 ≠ 1) :
    ((D.volume F).toReal : ℂ) * twistedOrbitalIntegral theta (delta s) (Q.measure s hs).quotient f =
      (μ.real (integralGL F.Carrier 2 : Set (GeneralLinear 2 F.Carrier)) : ℂ) *
        (if s ∈ P ∨ s⁻¹ ∈ P then z else 0) := by
  have hr : (if s ∈ P then 1 else s) = 1 ∨ (if s ∈ P then 1 else s) = s := by split <;> simp
  rw [twistedOrbitalIntegral, orbit_indicator hp hf hi,
    integral_indicator_const _ (isOpen_cosetImage _ (isOpen_integralGL 2) _).measurableSet,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, compact_image_volume F Q s hs _ hr]

end Langlands.Endoscopy.Classification.BinaryGL
