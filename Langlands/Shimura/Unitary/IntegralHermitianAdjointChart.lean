import Langlands.Algebra.CentralSimple.UnitaryMatrixOrderRescaling
import Langlands.GroupScheme.Examples.HermitianMatrixBasic
import Langlands.Shimura.Unitary.HermitianAdjointChart

/-! # Integral Gram matrices for involutions preserving a matrix order -/

noncomputable section

open Langlands.CentralSimple Langlands.GroupScheme.SU3Root
open Langlands.GroupScheme.HermitianMatrix

set_option autoImplicit false

namespace Langlands.Shimura.FiniteUnitary

variable {R L Γ : Type*} [CommRing R] [Field L] [Algebra R L]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (c : AlgebraInvolution R L)
  (hv : ∀ a, v (c a) = v a)

/-- A valuation-preserving coefficient involution restricts to the valuation subring. -/
def valuationSubringInvolution : RingInvolution v.valuationSubring := by
  let f (a : v.valuationSubring) : v.valuationSubring :=
    ⟨c a, (hv a).le.trans a.property⟩
  have hf : Function.Involutive f := fun a => Subtype.ext (c.apply_apply a)
  exact
    { bar :=
        { toFun := f
          invFun := f
          left_inv := hf
          right_inv := hf
          map_mul' := fun a b => Subtype.ext ((c.apply_mul a b).trans (mul_comm _ _))
          map_add' := fun a b => Subtype.ext (c.apply_add a b) }
      involutive := hf }

variable {n : ℕ}

local notation "O" => v.valuationSubring
local notation "M" => Matrix (Fin n) (Fin n) L
local notation "N" => Matrix (Fin n) (Fin n) (v.valuationSubring)
local notation "θ" => matrixTranspose c n

/-- When fixed scalars realize every valuation and a matrix involution preserves
the standard order, its adjoint is given by an invertible integral Hermitian matrix. -/
theorem exists_integralHermitianAdjoint (hn : 0 < n) (hc : ∃ a, c a ≠ a)
    (hscale : ∀ t : Γ, ∃ b : L, c b = b ∧ v b = t)
    (ρ : AlgebraInvolution R M)
    (hcenter : ∀ a : L, ρ (algebraMap L M a) = algebraMap L M (c a))
    (horder : ∀ X : M, (∀ i j, v (X i j) ≤ 1) → ∀ i j, v (ρ X i j) ≤ 1) :
    ∃ H : Form (valuationSubringInvolution v c hv) (Fin n),
      ∀ X : M, ρ X = (↑H.gram⁻¹ : N).map (O).toSubring.subtype * θ X *
        (H.gram : N).map (O).toSubring.subtype := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨G, hG, hρ⟩ := exists_hermitianGram_of_matrixInvolution c hn hc ρ hcenter
  have hformula (X : M) : ρ X = (↑G⁻¹ : M) * θ X * (G : M) :=
    (hρ X).trans (AlgebraInvolution.adjoint_apply _ _ _ _)
  have hsingle (i j : Fin n) : θ (Matrix.single j i (1 : L)) = Matrix.single i j 1 := by
    ext r s
    simp [Matrix.single_apply, and_comm, apply_ite]
  have hint (i j r s : Fin n) :
      v (((↑G⁻¹ : M) * Matrix.single i j (1 : L) * (G : M) : M) r s) ≤ 1 := by
    rw [← hsingle i j, ← hformula]
    apply horder
    intro k l
    simp only [Matrix.single_apply]
    split_ifs <;> simp
  obtain ⟨a, ha, haG, haInv⟩ := UnitaryMatrixOrder.exists_integral_rescaling v G hint
  obtain ⟨b, hbfix, hb⟩ := hscale (v a)
  have hb₀ : b ≠ 0 := by
    intro h
    exact ha ((Valuation.zero_iff v).mp (by rwa [h, map_zero, eq_comm] at hb))
  let X : M := b⁻¹ • (G : M)
  let Y : M := b • (↑G⁻¹ : M)
  have hX (i j : Fin n) : v (X i j) ≤ 1 := by
    simpa only [X, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hb] using haG i j
  have hY (i j : Fin n) : v (Y i j) ≤ 1 := by
    simpa only [Y, Matrix.smul_apply, smul_eq_mul, map_mul, hb] using haInv i j
  let X₀ : N := fun i j => ⟨X i j, hX i j⟩
  let Y₀ : N := fun i j => ⟨Y i j, hY i j⟩
  let incl : N →+* M := (O).toSubring.subtype.mapMatrix
  have hinj : Function.Injective incl := fun _ _ h =>
    Matrix.ext fun i j => Subtype.ext (congrArg (fun Z : M => Z i j) h)
  have hX₀ : incl X₀ = X := rfl
  have hY₀ : incl Y₀ = Y := rfl
  have hXY : X₀ * Y₀ = 1 := by
    apply hinj
    rw [map_mul, hX₀, hY₀, map_one]
    dsimp only [X, Y]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb₀, one_smul, G.mul_inv]
  have hYX : Y₀ * X₀ = 1 := by
    apply hinj
    rw [map_mul, hX₀, hY₀, map_one]
    dsimp only [X, Y]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb₀, one_smul, G.inv_mul]
  refine ⟨⟨⟨X₀, Y₀, hXY, hYX⟩, ?_⟩, fun Z => ?_⟩
  · apply hinj
    change θ X = X
    have hsmul : θ X = b⁻¹ • θ (G : M) := by
      ext i j
      change c (b⁻¹ * (G : M) j i) = b⁻¹ * c ((G : M) j i)
      rw [c.apply_mul, mul_comm, show c b⁻¹ = b⁻¹ from by
        have h : c (b * b⁻¹) = c 1 := congrArg c (mul_inv_cancel₀ hb₀)
        rw [c.apply_mul, hbfix, c.apply_one] at h
        exact eq_inv_of_mul_eq_one_left h]
    rw [hsmul, hG]
  · change ρ Z = Y * θ Z * X
    rw [hformula]
    dsimp only [X, Y]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb₀, one_smul]

end Langlands.Shimura.FiniteUnitary
