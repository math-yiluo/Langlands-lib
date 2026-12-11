import Langlands.Shimura.PEL.HarrisKottwitzRealTests

/-! # The real central character of the Harris coefficients -/

noncomputable section

open Algebra NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "s" => AlgebraInvolution.baseChange σ ℝ

attribute [local instance 100] LieRing.ofAssociativeRing

include C in
/-- A central real point commutes in the real algebra with every skew-adjoint element. -/
private theorem commute_skew_of_mem_center (z : Subgroup.center G) (X : B)
    (hX : s X = -X) : Commute z.val.realElement X := by
  let Y : D.realLieAlgebra := ⟨X, ⟨0, by rw [hX, add_neg_cancel, map_zero]⟩⟩
  let : Module.Finite ℚ A := D.finite_rat
  let b := Module.finBasis ℝ B
  apply b.ext_elem
  intro i
  let ℓ := b.coord i
  let l := ℓ.comp (LinearMap.mulLeft ℝ z.val.realElement)
  let r := ℓ.comp (LinearMap.mulRight ℝ z.val.realElement)
  have hl := D.hasDerivAt_realExp_smul C X l
  have hr := D.hasDerivAt_realExp_smul C X r
  have he (t : ℝ) : l (D.realExp C (t • X)) = r (D.realExp C (t • X)) := by
    change ℓ (z.val.realElement * D.realExp C (t • X)) =
      ℓ (D.realExp C (t • X) * z.val.realElement)
    have h := Subgroup.mem_center_iff.mp z.property (D.pointsExp C (t • Y))
    exact congrArg (fun g : G => ℓ g.realElement) h.symm
  rw [funext he] at hl
  exact hl.unique hr

include C in
/-- The algebra coordinate of a central real point commutes with the whole real algebra. -/
theorem realElement_commute_of_mem_center (z : Subgroup.center G) (x : B) :
    Commute z.val.realElement x := by
  obtain ⟨k, hk⟩ : ∃ k : F, cmConjugation E F k ≠ k := by
    by_contra! h
    apply cmConjugation_ne_one E F
    ext k
    exact h k
  let j : B := (1 : ℝ) ⊗ₜ[ℚ] algebraMap F A (k - cmConjugation E F k)
  have hunit : IsUnit j := by
    have ha : IsUnit (k - cmConjugation E F k) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hk.symm)
    exact (ha.map (algebraMap F A)).map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] B)
  have hj : s j = -j := by
    have h : cmConjugation E F (k - cmConjugation E F k) = -(k - cmConjugation E F k) := by
      rw [map_sub, cmConjugation_involutive E F, neg_sub]
    dsimp only [j]
    rw [AlgebraInvolution.baseChange_tmul, D.rationalInvolution_center, h, map_neg,
      TensorProduct.tmul_neg]
  have hcomm (y : B) : Commute j y := by
    induction y using TensorProduct.inductionOn with
    | tmul r a =>
      change (1 : ℝ) ⊗ₜ[ℚ] algebraMap F A (k - cmConjugation E F k) * (r ⊗ₜ[ℚ] a) =
        (r ⊗ₜ[ℚ] a) * ((1 : ℝ) ⊗ₜ[ℚ] algebraMap F A (k - cmConjugation E F k))
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, Algebra.commutes]
    | add x y hx hy => exact hx.add_right hy
  have hskew := commute_skew_of_mem_center D C z
  have h₁ : Commute z.val.realElement (x - s x) := hskew _ (by
    rw [AlgebraInvolution.apply_sub', AlgebraInvolution.apply_apply, neg_sub])
  have h₂ : Commute z.val.realElement (x + s x) := by
    have he := (hskew (j * (x + s x)) (by
      rw [AlgebraInvolution.apply_mul, AlgebraInvolution.apply_add,
        AlgebraInvolution.apply_apply, hj, mul_neg, add_comm (s x) x,
        ← (hcomm (x + s x)).eq])).eq
    apply hunit.mul_right_injective
    calc
      j * (z.val.realElement * (x + s x)) =
          z.val.realElement * (j * (x + s x)) := by
        rw [← mul_assoc, (hcomm z.val.realElement).eq, mul_assoc]
      _ = (j * (x + s x)) * z.val.realElement := he
      _ = j * ((x + s x) * z.val.realElement) := mul_assoc _ _ _
  have hsum := ((h₁.add_right h₂).smul_right (2⁻¹ : ℝ))
  have hx : (2⁻¹ : ℝ) • ((x - s x) + (x + s x)) = x := by
    rw [show (x - s x) + (x + s x) = (2 : ℝ) • x by rw [two_smul]; abel,
      smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  rwa [hx] at hsum

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "Gℂ" => AlgebraInvolution.Points (AlgebraInvolution.baseChange σ L) ℂ

private abbrev complexCoefficientPoint : G →* Gℂ :=
  (AlgebraInvolution.towerPoints σ L ℂ).comp
    (AlgebraInvolution.pointsMap σ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ))

include C in
/-- Base change carries the centre of the real point group into the centre of the
complex point group used by the coefficient representation. -/
private theorem complexCoefficientPoint_mem_center (z : Subgroup.center G) :
    complexCoefficientPoint (L := L) D z.val ∈ Subgroup.center Gℂ := by
  let f := ((AlgebraInvolution.towerMap L ℂ).restrictScalars ℚ).comp
    (AlgebraInvolution.changeCoefficients (A := A) ((Algebra.ofId ℝ ℂ).restrictScalars ℚ))
  have hf (a : A) :
      Commute (f z.val.realElement) ((1 : ℂ) ⊗ₜ[L] ((1 : L) ⊗ₜ[ℚ] a)) := by
    simpa [f] using (realElement_commute_of_mem_center D C z ((1 : ℝ) ⊗ₜ[ℚ] a)).map f
  have h (y : ℂ ⊗[L] (L ⊗[ℚ] A)) : Commute (f z.val.realElement) y := by
    induction y using TensorProduct.inductionOn with
    | tmul c y =>
      induction y using TensorProduct.inductionOn with
      | tmul l a =>
        have he : c ⊗ₜ[L] (l ⊗ₜ[ℚ] a) =
            (l • c) • ((1 : ℂ) ⊗ₜ[L] ((1 : L) ⊗ₜ[ℚ] a)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul,
            TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [he]
        exact (hf a).smul_right _
      | add x y hx hy => simpa only [TensorProduct.tmul_add] using hx.add_right hy
    | add x y hx hy => exact hx.add_right hy
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact (h (g.1.1 : ℂ ⊗[L] (L ⊗[ℚ] A))).eq.symm
  · exact mul_comm _ _

/-- A finite-dimensional algebraic coefficient irreducible over `ℂ` has a scalar
character on the full real centre. -/
def HarrisKottwitzCoefficientCentreStatement : Prop :=
  have := ‹IsScalarTower E F A›;
  ∀ [FiniteDimensional L W], IsIrreducibleCoefficient D ρ →
    ∃ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ

include C in
theorem hasCentralCharacter_coefficientRepresentation :
    HarrisKottwitzCoefficientCentreStatement D ρ := by
  intro _ hρ
  let τ : Representation ℂ Gℂ (ℂ ⊗[L] W) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act ℂ)
  let : τ.IsIrreducible := hρ
  let q : Subgroup.center G →* (τ.IntertwiningMap τ) :=
    { toFun := fun z => Representation.IntertwiningMap.centralMul τ
        (complexCoefficientPoint D z.val) (complexCoefficientPoint_mem_center D C z)
      map_one' := Representation.IntertwiningMap.ext (by
        change τ (complexCoefficientPoint D 1) = 1
        rw [map_one, map_one])
      map_mul' := fun z z' => Representation.IntertwiningMap.ext (by
        change τ (complexCoefficientPoint D (z.val * z'.val)) =
          τ (complexCoefficientPoint D z.val) * τ (complexCoefficientPoint D z'.val)
        rw [map_mul, map_mul]) }
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (τ.IntertwiningMap τ))
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := τ))
  refine ⟨(e.symm.toMonoidHom.comp q).toHomUnits, fun z x => ?_⟩
  exact (congrArg (fun T : τ.IntertwiningMap τ => T x) (e.apply_symm_apply (q z))).symm

end Langlands.Shimura.KottwitzReal
