import Langlands.Global.SimilitudeSecondKindCenter
import Langlands.Algebra.CentralSimple.MatrixInvolutionNormalForm
import Langlands.Algebra.CentralSimple.UnitaryDivisionSplitting
import Mathlib.Algebra.Module.Rat

/-! # Rational matrix adjoints for a second-kind involution and its twists -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution
open Matrix

section Matrix
variable {R D : Type*} [CommRing R] [Ring D] [Algebra R D]
  (θ : AlgebraInvolution R D) (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The transpose followed by the coefficient involution, allowing noncommutative entries. -/
def matrixStar : AlgebraInvolution R (Matrix ι ι D) where
  linear :=
    { toFun X i j := θ (X j i)
      map_add' X Y := by ext i j; exact θ.apply_add _ _
      map_smul' r X := by ext i j; exact θ.apply_smul _ _ }
  map_one := by
    ext i j
    change θ ((1 : Matrix ι ι D) j i) = _
    by_cases h : i = j
    · subst j; simp
    · simp [h, Ne.symm h]
  map_mul X Y := by
    ext i j
    change θ.linear (∑ k, X j k * Y k i) = ∑ k, θ (Y k i) * θ (X j k)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => θ.apply_mul _ _)
  involutive X := by ext i j; exact θ.apply_apply _

@[simp] theorem matrixStar_apply (X : Matrix ι ι D) (i j : ι) :
    θ.matrixStar ι X i j = θ (X j i) := rfl

end Matrix

variable {B : Type} [Ring B] [Algebra ℚ B] {D : Type} [Ring D] [Algebra ℚ D]
    {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A single rational matrix chart and its invertible hermitian Gram matrix. -/
structure IsMatrixAdjoint (σ : AlgebraInvolution ℚ B) (θ : AlgebraInvolution ℚ D)
    (e : B ≃ₐ[ℚ] Matrix ι ι D) (g : (Matrix ι ι D)ˣ) : Prop where
  hermitian : θ.matrixStar ι (g : Matrix ι ι D) = g
  adjoint : ∀ x, θ.matrixStar ι (e x) * g = (g : Matrix ι ι D) * e (σ x)

namespace IsMatrixAdjoint
variable {σ : AlgebraInvolution ℚ B} {θ : AlgebraInvolution ℚ D}
    {e : B ≃ₐ[ℚ] Matrix ι ι D} {g : (Matrix ι ι D)ˣ} (h : IsMatrixAdjoint σ θ e g)

include h in
/-- Twisting multiplies the Gram matrix on the right by the twisting unit. -/
theorem twist (u : Bˣ) (hu : σ (u:B) = u) :
    IsMatrixAdjoint (σ.hermitianTwist u hu) θ e (g * Units.map e.toAlgHom.toMonoidHom u) := by
  constructor
  · change θ.matrixStar ι ((g : Matrix ι ι D) * e (u:B)) = (g : Matrix ι ι D) * e (u:B)
    rw [apply_mul, h.hermitian, h.adjoint, hu]
  · intro x
    change θ.matrixStar ι (e x) * ((g : Matrix ι ι D) * e (u:B)) =
      ((g : Matrix ι ι D) * e (u:B)) * e ((σ.hermitianTwist u hu) x)
    rw [← mul_assoc, h.adjoint, mul_assoc, mul_assoc, ← _root_.map_mul, ← _root_.map_mul,
      hermitianTwist_apply, ← mul_assoc (u:B), ← mul_assoc (u:B), Units.mul_inv, one_mul]

end IsMatrixAdjoint

variable [Module.Finite ℚ B] [IsSimpleRing B] (σ : AlgebraInvolution ℚ B)
local notation "E" => RationalCenter B

/-- A rational simple algebra with involution of the second kind is the matrix
algebra of an invertible hermitian form over a rational division algebra with
involution of the second kind. -/
theorem exists_matrixAdjoint (hσ : σ.IsSecondKind) :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D)
      (_ : Module.Finite ℚ D) (θ : AlgebraInvolution ℚ D)
      (e : B ≃ₐ[ℚ] Matrix (Fin n) (Fin n) D) (g : (Matrix (Fin n) (Fin n) D)ˣ),
      θ.IsSecondKind ∧ IsMatrixAdjoint σ θ e g := by
  let c : E →+* E :=
    { toFun := σ.centerRestriction
      map_one' := σ.centerRestriction.apply_one
      map_zero' := σ.centerRestriction.apply_zero
      map_mul' := fun x y => (σ.centerRestriction.apply_mul x y).trans (mul_comm ..)
      map_add' := σ.centerRestriction.apply_add }
  obtain ⟨z,hz,hm⟩ := hσ
  have hc : ∃ w, c w ≠ w := ⟨⟨z,hz⟩, fun h => hm (congrArg Subtype.val h)⟩
  let : IsArtinianRing B := IsArtinianRing.of_finite E B
  obtain ⟨n,hn,D,_,_,_,⟨f⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite E B
  let : Algebra ℚ D := Algebra.compHom D (algebraMap ℚ E)
  let : IsScalarTower ℚ E D := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite ℚ D := Module.Finite.trans E D
  let : Algebra.IsCentral E (Matrix (Fin n) (Fin n) D) := Algebra.IsCentral.of_algEquiv E B _ f
  let : Algebra.IsCentral E D := Langlands.Algebra.CentralSimple.isCentral_of_matrix (ι := Fin n)
  let τ := fun X : Matrix (Fin n) (Fin n) D => f (σ (f.symm X))
  have ht (r : E) : τ (algebraMap E (Matrix (Fin n) (Fin n) D) r) =
      algebraMap E (Matrix (Fin n) (Fin n) D) (c r) := by
    unfold τ
    rw [f.symm.commutes, ← f.commutes]
    rfl
  obtain ⟨t,G,ha,hp,hi,hs,hG,hT⟩ := Langlands.Algebra.CentralSimple.exists_hermitian_normalForm c hc τ
    (by intro X Y; simp only [τ, map_add])
    (by intro X Y; simp only [τ, _root_.map_mul, apply_mul])
    (by intro X; simp only [τ, AlgEquiv.symm_apply_apply, apply_apply, AlgEquiv.apply_symm_apply]) ht
  let θ : AlgebraInvolution ℚ D :=
    { linear := { toFun := t, map_add' := ha, map_smul' := map_rat_smul (AddMonoidHom.mk' t ha) }
      map_one := by change t 1 = 1; simpa using hs 1
      map_mul := hp
      involutive := hi }
  let e := f.restrictScalars ℚ
  refine ⟨n,hn,D,inferInstance,inferInstance,inferInstance,θ,e,G⁻¹,?_,⟨?_,?_⟩⟩
  · obtain ⟨w,hw⟩ := hc
    exact ⟨algebraMap E D w, Subring.mem_center_iff.mpr fun x =>
      (Algebra.commutes w x).symm, fun h => hw ((algebraMap E D).injective ((hs w).symm.trans h))⟩
  · have he : (θ.matrixStar (Fin n)).units G = G := Units.ext hG
    exact congrArg Units.val (show (θ.matrixStar (Fin n)).units (G⁻¹) = G⁻¹ by rw [units_inv, he])
  · intro x
    have hx := hT (f x)
    simp only [τ, AlgEquiv.symm_apply_apply] at hx
    change (θ.matrixStar (Fin n)) (f x) * (↑G⁻¹ : Matrix (Fin n) (Fin n) D) =
      (↑G⁻¹ : Matrix (Fin n) (Fin n) D) * f (σ x)
    rw [hx, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
    rfl

end Langlands.Shimura.AlgebraInvolution
