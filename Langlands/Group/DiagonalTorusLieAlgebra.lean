import Langlands.Group.MatrixTorusFixingInnerProof
import Langlands.Stabilization.Elliptic.DualRealization.Algebraicity

/-! # The Lie algebra of a diagonalized complex dual torus -/

noncomputable section

open Matrix NormedSpace Langlands.LinearLieGroup Multiplicative
open Langlands.Group.AlgebraicMatrixPowers Langlands.Group.MatrixGroupLieAlgebra
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

namespace Langlands.Group.DiagonalTorusLie

variable {X : Type*} [AddCommGroup X]

/-- The complex character `x ↦ exp (H x)` of a lattice attached to an additive map `H : X → ℂ`. -/
def expChar (H : X →+ ℂ) : Multiplicative X →* ℂˣ where
  toFun x := Units.mk0 (Complex.exp (H x.toAdd)) (Complex.exp_ne_zero _)
  map_one' := by
    ext
    simp
  map_mul' x y := by
    ext
    simp [toAdd_mul, map_add, Complex.exp_add]

@[simp] theorem coe_expChar_apply (H : X →+ ℂ) (x : X) :
    (expChar H (ofAdd x) : ℂ) = Complex.exp (H x) := rfl

/-- Every complex character of a free lattice is the exponential of an additive map. -/
theorem exists_expChar_eq [Module.Free ℤ X] (z : Multiplicative X →* ℂˣ) :
    ∃ H : X →+ ℂ, expChar H = z := by
  let b := Module.Free.chooseBasis ℤ X
  let H : X →ₗ[ℤ] ℂ := b.constr ℤ (fun k => Complex.log (z (ofAdd (b k)) : ℂ))
  refine ⟨H.toAddMonoidHom, ?_⟩
  let f₁ : X →ₗ[ℤ] Additive ℂˣ := (expChar H.toAddMonoidHom).toAdditive.toIntLinearMap
  let f₂ : X →ₗ[ℤ] Additive ℂˣ := z.toAdditive.toIntLinearMap
  have hf : f₁ = f₂ := by
    refine b.ext fun k => ?_
    apply Additive.toMul.injective
    apply Units.ext
    change Complex.exp (H (b k)) = (z (ofAdd (b k)) : ℂ)
    rw [show H (b k) = Complex.log (z (ofAdd (b k)) : ℂ) from b.constr_basis ℤ _ k]
    exact Complex.exp_log (Units.ne_zero _)
  refine MonoidHom.ext fun x => ?_
  have := congrArg (fun f : X →ₗ[ℤ] Additive ℂˣ => (f x.toAdd).toMul) hf
  exact this

/-- Additive complex functionals separate the points of a free lattice. -/
theorem eq_of_forall_addMonoidHom [Module.Free ℤ X] {x y : X}
    (h : ∀ H : X →+ ℂ, H x = H y) : x = y := by
  apply Langlands.Stabilization.Elliptic.DualRealization.eq_of_forall_char
  intro z
  obtain ⟨H, rfl⟩ := exists_expChar_eq z
  apply Units.ext
  rw [coe_expChar_apply, coe_expChar_apply, h H]

/-- A real one-parameter family `t ↦ exp (t c)` that is identically `1` has `c = 0`. -/
theorem eq_zero_of_forall_exp_real_mul_eq_one {c : ℂ}
    (h : ∀ t : ℝ, Complex.exp ((t : ℂ) * c) = 1) : c = 0 := by
  by_contra hc
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  set t : ℝ := 1 / ‖c‖ with ht
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (h t)
  have hnorm : ‖(t : ℂ) * c‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), ht,
      one_div, inv_mul_cancel₀ hpos.ne']
  rw [hk, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_two,
    Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hnorm
  have hk0 : (k : ℝ) ≠ 0 := by
    intro h0
    rw [h0] at hnorm
    simp at hnorm
  have hk1 : 1 ≤ |(k : ℝ)| := by
    have : (k : ℤ) ≠ 0 := by exact_mod_cast hk0
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  nlinarith [Real.two_le_pi]

/-! ### The Lie algebra of a diagonalized torus -/

section Torus

open Langlands.Group.MatrixTorusFixingInner

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The exponential of a diagonal matrix is the diagonal matrix of exponentials. -/
theorem coe_expUnit_diagonal (d : Fin n → ℂ) :
    ((expUnit Mat (diagonal d) : GL (Fin n) ℂ) : Mat) = diagonal fun i => Complex.exp (d i) := by
  rw [coe_expUnit]
  refine (Matrix.exp_diagonal d).trans ?_
  rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-- The matrix `p⁻¹ diag (H (w i)) p` attached to an additive map `H : X → ℂ`: for a torus
diagonalized by `p` with weights `w`, this is the infinitesimal generator of the one-parameter
subgroup `t ↦ exp (t H)` of characters. -/
def torusLie (p : GL (Fin n) ℂ) (w : Fin n → X) : (X →+ ℂ) →ₗ[ℂ] Mat where
  toFun H := conj p⁻¹ (diagonal fun i => H (w i))
  map_add' H H' := by
    rw [← conj_add, diagonal_add]
    rfl
  map_smul' c H := by
    rw [RingHom.id_apply, ← conj_smul, ← diagonal_smul]
    rfl

theorem torusLie_apply (p : GL (Fin n) ℂ) (w : Fin n → X) (H : X →+ ℂ) :
    torusLie p w H = conj p⁻¹ (diagonal fun i => H (w i)) := rfl

theorem conj_torusLie (p : GL (Fin n) ℂ) (w : Fin n → X) (H : X →+ ℂ) :
    conj p (torusLie p w H) = diagonal fun i => H (w i) :=
  conj_conj_inv p _

variable (j : (Multiplicative X →* ℂˣ) →* GL (Fin n) ℂ) {p : GL (Fin n) ℂ} {w : Fin n → X}

/-- `exp (torusLie H)` is the image of the character `exp ∘ H`. -/
theorem expUnit_torusLie
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (H : X →+ ℂ) : expUnit Mat (torusLie p w H) = j (expChar H) := by
  have h1 : expUnit Mat (diagonal fun i => H (w i)) = p * j (expChar H) * p⁻¹ := by
    ext1
    rw [hp, coe_expUnit_diagonal]
    rfl
  rw [torusLie_apply, conj, expUnit_conj, h1]
  group

/-- The matrices `torusLie H` lie in the Lie algebra of the torus. -/
theorem torusLie_mem
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hS : IsPolynomiallyDefined j.range) (H : X →+ ℂ) :
    torusLie p w H ∈ lieAlgebra j.range hS := by
  rw [mem_lieAlgebra_iff]
  intro t
  rw [← Complex.coe_smul, ← LinearMap.map_smul, expUnit_torusLie j hp]
  exact ⟨_, rfl⟩

/-- Every element of the Lie algebra of the torus has the form `torusLie H`. -/
theorem exists_torusLie_eq (hj : Function.Injective j)
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hS : IsPolynomiallyDefined j.range) {Y : Mat} (hY : Y ∈ lieAlgebra j.range hS) :
    ∃ H : X →+ ℂ, torusLie p w H = Y := by
  have hp' : ∀ s ∈ j.range, ∃ d : Fin n → ℂ, ((p * s * p⁻¹ : GL (Fin n) ℂ) : Mat) = diagonal d := by
    rintro _ ⟨z, rfl⟩
    exact ⟨_, hp z⟩
  have hd := conj_mem_offDiagZero hS hp' hY
  set y : Fin n → ℂ := fun i => conj p Y i i with hy
  have hY' : conj p Y = diagonal y := by
    ext i k
    by_cases hik : i = k
    · subst hik
      simp [y]
    · rw [hd i k hik, diagonal_apply_ne _ hik]
  have hz : ∀ t : ℝ, ∃ z : Multiplicative X →* ℂˣ,
      ∀ i, (z (ofAdd (w i)) : ℂ) = Complex.exp (t * y i) := by
    intro t
    obtain ⟨z, hz⟩ := mem_lieAlgebra_iff.mp hY t
    refine ⟨z, fun i => ?_⟩
    have h1 := hp z
    have h2 : (p * expUnit Mat (t • Y) * p⁻¹ : GL (Fin n) ℂ) =
        expUnit Mat (diagonal fun i => (t : ℂ) * y i) := by
      rw [← expUnit_conj]
      congr 1
      rw [Matrix.mul_smul, Matrix.smul_mul]
      change t • conj p Y = _
      rw [hY']
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [Complex.real_smul]
      · simp [diagonal_apply_ne _ hab]
    rw [hz, h2, coe_expUnit_diagonal] at h1
    have h3 := congrFun (congrFun h1 i) i
    simp only [diagonal_apply_eq] at h3
    exact h3.symm
  let φ : (Fin n → ℤ) →+ X := (Fintype.linearCombination ℤ w).toAddMonoidHom
  let ψ : (Fin n → ℤ) →+ ℂ := (Fintype.linearCombination ℤ y).toAddMonoidHom
  have hφi : ∀ i, φ (Pi.single i 1) = w i := fun i => by
    simp [φ, Fintype.linearCombination_apply_single]
  have hφ : Function.Surjective φ := by
    intro x
    have hx := Langlands.Stabilization.Elliptic.DualRealization.closure_weights_eq_top
      j hj p w hp x
    have hle : AddSubgroup.closure (Set.range w) ≤ φ.range := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, hφi i⟩
    exact hle hx
  have hker : φ.ker ≤ ψ.ker := by
    intro c hc
    rw [AddMonoidHom.mem_ker] at hc ⊢
    apply eq_zero_of_forall_exp_real_mul_eq_one
    intro t
    obtain ⟨z, hz⟩ := hz t
    have h0 : (z (ofAdd (φ c)) : ℂ) = 1 := by
      rw [hc, ofAdd_zero, map_one, Units.val_one]
    rw [← h0]
    simp only [φ, ψ, LinearMap.toAddMonoidHom_coe, Fintype.linearCombination_apply, ofAdd_sum,
      map_prod, ofAdd_zsmul, map_zpow, Units.coe_prod, Units.val_zpow_eq_zpow_val, hz,
      Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, ← Complex.exp_int_mul]
    ring_nf
  refine ⟨φ.liftOfSurjective hφ ⟨ψ, hker⟩, ?_⟩
  have hHw : (fun i => φ.liftOfSurjective hφ ⟨ψ, hker⟩ (w i)) = y := by
    funext i
    rw [← hφi i, AddMonoidHom.liftOfRightInverse_comp_apply]
    simp [ψ, Fintype.linearCombination_apply_single]
  rw [torusLie_apply, hHw, ← hY', conj_inv_conj]

/-- The map `torusLie` is injective. -/
theorem torusLie_injective (hj : Function.Injective j)
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ))) :
    Function.Injective (torusLie p w) := by
  refine (injective_iff_map_eq_zero (torusLie p w)).mpr fun H hH => ?_
  have hd : (diagonal fun i => H (w i)) = 0 := by
    rw [← conj_torusLie p w H, hH]
    simp [conj]
  have hw : ∀ i, H (w i) = 0 := fun i => by
    simpa using congrFun (congrFun hd i) i
  ext x
  have hx := Langlands.Stabilization.Elliptic.DualRealization.closure_weights_eq_top
    j hj p w hp x
  have hle : AddSubgroup.closure (Set.range w) ≤ H.ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hw i
  exact AddMonoidHom.mem_ker.mp (hle hx)

/-- For a free lattice, the torus is the exponential image of its Lie algebra, hence connected. -/
theorem isConnected_range [Module.Free ℤ X]
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hS : IsPolynomiallyDefined j.range) :
    IsConnected (j.range : Set (GL (Fin n) ℂ)) := by
  have he : (j.range : Set (GL (Fin n) ℂ)) =
      expUnit Mat '' (lieAlgebra j.range hS : Set Mat) := by
    ext g
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨H, rfl⟩ := exists_expChar_eq z
      exact ⟨_, torusLie_mem j hp hS H, expUnit_torusLie j hp H⟩
    · rintro ⟨Y, hY, rfl⟩
      exact expUnit_mem hY
  rw [he]
  refine IsConnected.image ?_ _ (continuous_expUnit (𝔸 := Mat)).continuousOn
  exact ((lieAlgebra j.range hS).toSubmodule.restrictScalars ℝ).convex.isConnected
    ⟨0, zero_mem _⟩

variable {G : Subgroup (GL (Fin n) ℂ)} (hG : IsPolynomiallyDefined G)

/-- For a free lattice, the Lie algebra of a self-centralizing torus is a Cartan subalgebra. -/
theorem isCartanSubalgebra [Module.Free ℤ X]
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hS : IsPolynomiallyDefined j.range)
    (hcent : G ⊓ Subgroup.centralizer (j.range : Set (GL (Fin n) ℂ)) = j.range)
    (hSG : j.range ≤ G) :
    ((lieAlgebra j.range hS).comap (lieAlgebra G hG).incl).IsCartanSubalgebra :=
  isCartanSubalgebra_torus hG hS (p := p) (by rintro _ ⟨z, rfl⟩; exact ⟨_, hp z⟩)
    (isConnected_range j hp hS) hcent hSG

/-- The Lie algebra of the torus, as a subalgebra of the Lie algebra of `G`, is identified with
the additive complex functionals on the lattice. -/
def torusCartanEquiv (hj : Function.Injective j)
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hS : IsPolynomiallyDefined j.range) (hSG : j.range ≤ G) :
    (X →+ ℂ) ≃ₗ[ℂ] (lieAlgebra j.range hS).comap (lieAlgebra G hG).incl :=
  LinearEquiv.ofBijective
    { toFun := fun H => ⟨⟨torusLie p w H, lieAlgebra_mono hG hSG (torusLie_mem j hp hS H)⟩,
        (LieSubalgebra.mem_comap ..).mpr (torusLie_mem j hp hS H)⟩
      map_add' := fun H H' => Subtype.ext (Subtype.ext (map_add _ H H'))
      map_smul' := fun c H => Subtype.ext (Subtype.ext (map_smul _ c H)) }
    ⟨fun H H' h => torusLie_injective j hj hp
      (congrArg (fun Y : (lieAlgebra j.range hS).comap (lieAlgebra G hG).incl => (Y.1.1 : Mat)) h),
     fun Y => by
      obtain ⟨H, hH⟩ := exists_torusLie_eq j hj hp hS Y.2
      exact ⟨H, Subtype.ext (Subtype.ext hH)⟩⟩

theorem coe_torusCartanEquiv (hj : Function.Injective j)
    (hp : ∀ z, (p * j z * p⁻¹).val = diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hS : IsPolynomiallyDefined j.range) (hSG : j.range ≤ G) (H : X →+ ℂ) :
    ((torusCartanEquiv j hG hj hp hS hSG H : lieAlgebra G hG) : Mat) = torusLie p w H :=
  rfl

end Torus

end Langlands.Group.DiagonalTorusLie
