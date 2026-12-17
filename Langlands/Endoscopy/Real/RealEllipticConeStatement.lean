import Langlands.Endoscopy.Real.RealEllipticSingularStatement

/-! # The real tangent space and dilation of a principal section -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EllipticFiltration EllipticKilling EllipticTriple EllipticPosition EllipticVector
  EllipticSpin EllipticWord EllipticDescent EllipticSplitting EllipticToral EllipticSingular

attribute [local instance 100] LieRing.ofAssociativeRing

namespace EllipticCone

variable {m : ℕ}

/-- The real form before passage to an elliptic Cartan. -/
def Rational (X : algebra m) : Prop :=
  ∀ i j, star (matrix X (realIndex m i) (realIndex m j)) = matrix X i j

end EllipticCone

open EllipticCone

/-- Real transversality of the slice to the orbit at its nilpotent base point. -/
def RealEllipticConeStatement : Prop :=
  ∀ (m : ℕ) [NeZero m] (E : algebra m), Principal E → ∀ T : algebra m, Rational T →
    ∃ X C : algebra m, Rational X ∧ Rational C ∧ ⁅E,C⁆ = 0 ∧ ⁅X,nilpotent m⁆ + C = T


namespace EllipticCone

universe u

variable {m : ℕ} [NeZero m]

/-- Twice the signed grading is integral in the simply connected cocharacter lattice. -/
def cochar (m : ℕ) [NeZero m] : Y m := ∑ i, level i • twice i

theorem cochar_apply (i : EvenOrthogonal.Half m) : (cochar m).val i = 2 * level i := by
  change axis i (cochar m) = _
  simp only [cochar, map_sum, map_smul, smul_eq_mul, axis, LinearMap.coe_mk, AddHom.coe_mk,
    twice_apply]
  simp [mul_comm]

def dilation (m : ℕ) [NeZero m] (z : ℂˣ) : Point (X m) := evaluate (pairing (cochar m)) z

theorem dilation_quasi (z : ℂˣ) (hz : star z = z) : quasi (dilation m z) = dilation m z := by
  have h : dilation m z ∈ fixed (diagram m) := by
    rw [project_fixed]
    change z ^ (cochar m).val none = 1
    rw [cochar_apply, level, mul_zero, zpow_zero]
  apply MonoidHom.ext
  intro x
  have he : dilation m z (outer m x) = dilation m z x := by
    unfold outer
    split
    · exact h x
    rfl
  change star (dilation m z (outer m x)) = _
  rw [he]
  change star (z ^ x.toAdd (cochar m)) = z ^ x.toAdd (cochar m)
  rw [star_zpow, hz]

theorem torus_value (z : ℂˣ) (i : EvenOrthogonal.Index m) :
    torus (project (dilation m z)) i = z.val ^ (2 * grade i) := by
  cases i with
  | inl i =>
    change ((z ^ (cochar m).val i : ℂˣ) : ℂ) = _
    rw [cochar_apply, Units.val_zpow_eq_zpow_val]
    rfl
  | inr i =>
    change (((z ^ (cochar m).val i)⁻¹ : ℂˣ) : ℂ) = _
    rw [cochar_apply, ← zpow_neg, Units.val_zpow_eq_zpow_val, EllipticFiltration.grade, mul_neg]

variable {G : Type u} [Group G] [MulAction G (algebra m)] {ρ : G →* Mat m}
  {ι : Point (X m) →* G} {U V : Subgroup G} {S A : MulAut G} {τ F : algebra m → algebra m}
  {E Z : algebra m}

theorem act_weight (r : Realization ρ U V matrix) (t : VectorTorus ρ ι) (z : ℂˣ)
    (d : ℤ) (X : algebra m) (hx : ⁅grading m,X⁆ = (2 * (d : ℂ)) • X) :
    ι (dilation m z) • X = (z.val ^ (2 * d)) • X := by
  apply matrix_injective
  ext i j
  have hs (c : ℂ) : matrix (c • X) = c • matrix X := map_smul LinearMap.toMatrix' c X.val
  rw [r.equivariant, ← map_inv ι, t.weights, t.weights, Matrix.mul_diagonal, Matrix.diagonal_mul,
    hs, Matrix.smul_apply, smul_eq_mul, torus_value,
    show (dilation m z)⁻¹ = dilation m z⁻¹ from (map_inv (evaluate (pairing (cochar m))) z).symm,
    torus_value, Units.val_inv_eq_inv_val]
  by_cases he : matrix X i j = 0
  · simp [he]
  have hl := bracket X i j
  rw [hx, hs, Matrix.smul_apply, smul_eq_mul] at hl
  have hcast := mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (mul_right_cancel₀ he hl)
  have hd : d = grade i - grade j := by exact_mod_cast hcast
  rw [hd, mul_sub, zpow_sub₀ z.ne_zero, inv_zpow, div_eq_mul_inv]
  ring

omit [NeZero m] [MulAction G (algebra m)] in
theorem conjugate_product (ρ : G →* Mat m) (g : G) (B C : Mat m) :
    ρ g * B * ρ g⁻¹ * (ρ g * C * ρ g⁻¹) = ρ g * (B * C) * ρ g⁻¹ := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc (ρ g * B), ← map_mul, inv_mul_cancel,
    map_one, mul_one, mul_assoc (ρ g)]

omit [NeZero m] in
theorem transform (r : Realization ρ U V matrix) (g : G) (X C : algebra m) (h : ⁅X,C⁆ = 0) :
    ⁅g • X, g • C⁆ = 0 := by
  have he : matrix X * matrix C = matrix C * matrix X := by
    apply sub_eq_zero.mp
    rw [← matrix_lie, h]
    exact map_zero LinearMap.toMatrix'
  apply matrix_injective
  rw [matrix_lie, r.equivariant, r.equivariant, conjugate_product, conjugate_product, he, sub_self]
  exact (map_zero LinearMap.toMatrix').symm

omit [NeZero m] in
theorem sub_action (r : Realization ρ U V matrix) (g : G) (X C : algebra m) :
    g • (X - C) = g • X - g • C := by
  have hs (B D : algebra m) : matrix (B - D) = matrix B - matrix D :=
    map_sub LinearMap.toMatrix' B.val D.val
  apply matrix_injective
  rw [r.equivariant, hs, hs, r.equivariant, r.equivariant, mul_sub, sub_mul]

theorem scale_slice (r : Realization ρ U V matrix) (t : VectorTorus ρ ι)
    (a : Actions ρ matrix U V S A τ F) (p : Principal E) (hz : Slice E Z)
    {c : ℝ} (hc : 0 < c) :
    ∃ g : G, S g = g ∧ Slice E (g • ((c : ℂ) • Z)) := by
  let z : ℂˣ := Units.mk0 (Real.sqrt c) (by exact_mod_cast (Real.sqrt_pos.mpr hc).ne')
  let g := ι (dilation m z)
  have hfix : S g = g := by
    rw [show g = ι _ from rfl, EllipticKernel.quasi_action t a.real, dilation_quasi]
    apply Units.ext
    simp [z]
  have hz2 : z.val ^ (2 : ℤ) = (c : ℂ) := by
    change (↑(Real.sqrt c) : ℂ) ^ (2 : ℤ) = _
    norm_cast
    simpa using Real.sq_sqrt hc.le
  have he : g • E = (c : ℂ) • E := by
    have hh := act_weight r t z 1 E (by simpa using p.triple.lie_h_e_smul ℂ)
    rw [mul_one, hz2] at hh
    exact hh
  have hf : g • nilpotent m = (c : ℂ)⁻¹ • nilpotent m := by
    have hh := act_weight r t z (-1) (nilpotent m) (by simpa using p.triple.lie_lie_smul_f ℂ)
    rw [mul_neg_one, zpow_neg, hz2] at hh
    exact hh
  refine ⟨g,hfix,?_⟩
  have ht := transform r g E (Z - nilpotent m) hz
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [he, sub_action r, hf, smul_lie, smul_eq_zero_iff_right hc'] at ht
  rw [Slice, scalar r, show (c : ℂ) • (g • Z) - nilpotent m =
    (c : ℂ) • (g • Z - (c : ℂ)⁻¹ • nilpotent m) by rw [smul_sub, smul_inv_smul₀ hc'], lie_smul,
    ht, smul_zero]

open Filter Topology

variable {D : Module.Dual ℂ (algebra m)} {W : algebra m}

/-- Pointwise convergence to the imaginary Whittaker functional in the asymptotic cone
of the coadjoint orbit of `D` under real points. -/
def InCone (S : MulAut G) (D : Module.Dual ℂ (algebra m)) : Prop :=
  ∃ (c : ℕ → ℝ) (g : ℕ → G), (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 0) ∧
    (∀ n, S (g n) = g n) ∧ ∀ T, Tendsto (fun n => (c n : ℂ) * D (g n • T)) atTop
      (𝓝 (Complex.I * functional T))

/-- Local saturation of the affine slice by real points, in the matrix topology. -/
def LocalCover (S : MulAut G) (E : algebra m) : Prop :=
  ∀ᶠ M in 𝓝 (matrix (nilpotent m)), ∀ Y : algebra m, matrix Y = M → Rational Y →
    ∃ (q : G) (Z : algebra m), S q = q ∧ Slice E Z ∧ q • Z = Y

theorem normalized (k : RealEllipticKillingStatement) (X : algebra m) (i j : EvenOrthogonal.Index m) :
    (Complex.I * (4 * (m : ℂ)))⁻¹ * killingForm ℂ (algebra m) (Complex.I • X) (paired j i) =
      matrix X i j := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
    show killingForm ℂ (algebra m) X (paired j i) = killingForm ℂ (algebra m) (paired j i) X by
      rw [k,k,Matrix.trace_mul_comm], unit_pairing k, ← mul_assoc Complex.I (4 * (m : ℂ)),
    inv_mul_cancel_left₀ (mul_ne_zero Complex.I_ne_zero four_ne)]

theorem limit (k : RealEllipticKillingStatement) (r : Realization ρ U V matrix)
    (hd : D = killingForm ℂ (algebra m) (Complex.I • W))
    {c : ℕ → ℝ} {g : ℕ → G}
    (hl : ∀ T, Tendsto (fun n => (c n : ℂ) * D (g n • T)) atTop (𝓝 (Complex.I * functional T))) :
    Tendsto (fun n => matrix ((c n : ℂ) • ((g n)⁻¹ • W))) atTop (𝓝 (matrix (nilpotent m))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have he (n : ℕ) : (c n : ℂ) * D (g n • paired j i) =
      killingForm ℂ (algebra m) (Complex.I • ((c n : ℂ) • ((g n)⁻¹ • W))) (paired j i) := by
    rw [hd, ← invariant k r (g n) (Complex.I • _) (paired j i), scalar r, scalar r, smul_inv_smul,
      smul_comm Complex.I (c n : ℂ), map_smul (killingForm ℂ (algebra m)) (c n : ℂ), LinearMap.smul_apply, smul_eq_mul]
  have hf : Complex.I * functional (paired j i) =
      killingForm ℂ (algebra m) (Complex.I • nilpotent m) (paired j i) := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, dual_nilpotent k]
  have ht := (hl (paired j i)).const_mul (Complex.I * (4 * (m : ℂ)))⁻¹
  simp only [he, hf, normalized k] at ht
  exact ht

omit [NeZero m] in
theorem rational (r : Realization ρ U V matrix) (a : Actions ρ matrix U V S A τ F)
    (hw : τ W = W) (g : G) (hg : S g = g) (c : ℝ) : Rational ((c : ℂ) • (g⁻¹ • W)) := by
  have he : τ (g⁻¹ • W) = g⁻¹ • W := by rw [a.real_smul r, hw, map_inv, hg]
  have hm (Y : algebra m) : matrix ((c : ℂ) • Y) = (c : ℂ) • matrix Y :=
    map_smul LinearMap.toMatrix' _ Y.val
  intro i j
  rw [hm, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, star_mul,
    ← a.realLie, he, Complex.star_def, Complex.conj_ofReal, mul_comm]

theorem InCone.meets (k : RealEllipticKillingStatement) (r : Realization ρ U V matrix)
    (t : VectorTorus ρ ι) (a : Actions ρ matrix U V S A τ F)
    (p : Principal E) (ho : LocalCover S E) (hw : τ W = W)
    (hd : D = killingForm ℂ (algebra m) (Complex.I • W)) (hl : InCone S D) : Meets S D E := by
  obtain ⟨c,g,hc,_,hg,ht⟩ := hl
  obtain ⟨n,hn⟩ := ((limit k r hd ht).eventually ho).exists
  obtain ⟨q,Z,hq,hz,he⟩ := hn _ rfl (rational r a hw _ (hg n) (c n))
  obtain ⟨b,hb,hs⟩ := scale_slice r t a p hz (inv_pos.mpr (hc n))
  rw [meets_iff k r hd]
  refine ⟨g n * q * b⁻¹,_,by rw [map_mul, map_mul, map_inv, hg, hq, hb],hs,?_⟩
  have hnz : (c n : ℂ) ≠ 0 := by exact_mod_cast (hc n).ne'
  rw [mul_smul, inv_smul_smul, mul_smul, scalar r, he, Complex.ofReal_inv,
    inv_smul_smul₀ hnz, smul_inv_smul]

end EllipticCone

end Langlands.Endoscopy.Real
