import Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignModel
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.CentralizerMass
import Langlands.Representation.RealReductive.UnitaryCartan.LieStructure
import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialGeneration
import Langlands.Geometry.Manifold.LinearLieGroup.Units
import Langlands.Representation.Archimedean.OneParameterRepresentationIntertwiner
import Langlands.Representation.RealReductive.Instances.UnitaryConnectedRealPointsProof

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.UnitaryEulerPoincare

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.LinearLieGroup
open Langlands.Archimedean

/-! ## Intertwining on a connected linear Lie group -/

section Generic

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem expG_smul_zero {H : Subgroup Aˣ} {L : Submodule ℝ A} (h : IsExpLieAlgebra H L)
    (X : L) : h.expG ((0 : ℝ) • X) = 1 := by
  apply Subtype.ext
  apply Units.ext
  change NormedSpace.exp (((0 : ℝ) • X : L) : A) = 1
  rw [zero_smul, Submodule.coe_zero, NormedSpace.exp_zero]

/-- On a connected linear Lie group, a linear map intertwining the derivatives of two
representations along every one-parameter subgroup intertwines the representations. -/
theorem intertwines_of_isExpLieAlgebra {H : Subgroup Aˣ} {L : Submodule ℝ A}
    (h : IsExpLieAlgebra H L) (hconn : ∀ g : H, g ∈ Subgroup.connectedComponentOfOne H)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W]
    [Module ℂ W] (ρ : Representation ℂ H V) (τ : Representation ℂ H W)
    (P : L → Module.End ℂ V) (Q : L → Module.End ℂ W)
    (hρ : ∀ X v (ℓ : V →ₗ[ℂ] ℂ),
      HasDerivAt (fun t : ℝ => ℓ (ρ (h.expG (t • X)) v)) (ℓ (P X v)) 0)
    (hτ : ∀ X w (ℓ : W →ₗ[ℂ] ℂ),
      HasDerivAt (fun t : ℝ => ℓ (τ (h.expG (t • X)) w)) (ℓ (Q X w)) 0)
    (e : V →ₗ[ℂ] W) (he : ∀ X v, e (P X v) = Q X (e v)) (g : H) (v : V) :
    e (ρ g v) = τ g (e v) := by
  let K : Subgroup H :=
    { carrier := {g | ∀ v, e (ρ g v) = τ g (e v)}
      one_mem' := fun v => by simp
      mul_mem' := fun {a b} ha hb v => by
        change e ((ρ (a * b)) v) = τ (a * b) (e v)
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
      inv_mem' := fun {a} ha v => by
        change e (ρ a⁻¹ v) = τ a⁻¹ (e v)
        calc e (ρ a⁻¹ v) = τ a⁻¹ (τ a (e (ρ a⁻¹ v))) := by
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
                Module.End.one_apply]
          _ = τ a⁻¹ (e (ρ a (ρ a⁻¹ v))) := by rw [ha]
          _ = τ a⁻¹ (e v) := by
              rw [← Module.End.mul_apply (ρ a), ← map_mul, mul_inv_cancel, map_one,
                Module.End.one_apply] }
  have hexp : Set.range h.expG ⊆ K := by
    rintro _ ⟨X, rfl⟩ v
    have := intertwines_oneParameter_of_derivatives ρ τ (fun t : ℝ => h.expG (t • X))
      (expG_smul_zero h X) (fun s t => h.expG_add_smul X s t) (P X) (Q X) (hρ X) (hτ X) e
      (he X) 1 v
    simpa only [one_smul] using this
  have hK := (Subgroup.closure_le K).mpr hexp
  rw [h.closure_range_expG] at hK
  exact hK (hconn g) v

end Generic

/-! ## Exponential curves in `GL_n(ℂ)` -/

section Matrices

variable {n : ℕ}

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

/-- The entries of `t ↦ exp (t X)` have the entries of `X` as derivatives at `0`. -/
theorem hasDerivAt_exp_entry (X : MatrixAlgebra n) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) () a b) (X () a b) 0 := by
  let E : MatrixAlgebra n →ₗ[ℝ] ℂ :=
    { toFun := fun Y => Y () a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hE := (LinearMap.toContinuousLinearMap E).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0)
  exact hE.congr_deriv (by simp [E]; rfl)

/-- The one-parameter subgroups of `U(p, q)` are unitary tangent curves. -/
theorem isUnitaryTangent_expG (p : ℕ) (X : unitaryLie Unit n fun _ => p) :
    IsUnitaryTangent (productUnitaryInvolution Unit n fun _ => p)
      (fun t : ℝ => (isExpLieAlgebra_unitaryLie Unit n fun _ => p).expG (t • X))
      (X : MatrixAlgebra n) := by
  refine ⟨expG_smul_zero _ X, fun a b => ?_⟩
  exact hasDerivAt_exp_entry (X : MatrixAlgebra n) a b

/-- The one-parameter subgroups of `GL_n(ℂ)` are complex tangent curves. -/
theorem isComplexTangent_expG (X : (⊤ : Submodule ℝ (MatrixAlgebra n))) :
    IsComplexTangent
      (fun t : ℝ => ((isExpLieAlgebra_top (𝔸 := MatrixAlgebra n)).expG (t • X) : ComplexGroup n))
      (X : MatrixAlgebra n) := by
  refine ⟨congrArg Subtype.val (expG_smul_zero _ X), fun a b => ?_⟩
  exact hasDerivAt_exp_entry (X : MatrixAlgebra n) a b

/-- `U(p, q)` is connected. -/
theorem mem_connectedComponentOfOne_unitary (p : ℕ)
    (g : (productUnitaryInvolution Unit n fun _ => p).unitary) :
    g ∈ Subgroup.connectedComponentOfOne (productUnitaryInvolution Unit n fun _ => p).unitary := by
  obtain ⟨γ, hγ, h0, h1⟩ := exists_pi_signatureUnitary_curve (n := n) (fun _ : Unit => p) g
  exact (isPreconnected_range hγ).subset_connectedComponent ⟨0, h0⟩ ⟨1, h1⟩

/-- `GL_n(ℂ)` is connected: the complex line through `1` and `g` meets the singular matrices in
finitely many points. -/
theorem mem_connectedComponentOfOne_top (g : (⊤ : Subgroup (ComplexGroup n))) :
    g ∈ Subgroup.connectedComponentOfOne (⊤ : Subgroup (ComplexGroup n)) := by
  classical
  let D : Matrix (Fin n) (Fin n) ℂ := matrixOf (g : ComplexGroup n) - 1
  let L (z : ℂ) : MatrixAlgebra n := 1 + z • (((g : ComplexGroup n) : MatrixAlgebra n) - 1)
  let P : Polynomial ℂ := Matrix.det
    (1 + (Polynomial.X : Polynomial ℂ) • D.map (Polynomial.C : ℂ →+* Polynomial ℂ))
  have hL (z : ℂ) : P.eval z = (L z ()).det := by
    unfold P
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [L, D, matrixOf, Matrix.one_apply]
    split_ifs <;> simp
  have hL1 : L 1 = ((g : ComplexGroup n) : MatrixAlgebra n) := by simp [L]
  have h0 : P.eval 0 = 1 := by rw [hL]; simp [L]
  have h1 : P.eval 1 ≠ 0 := by
    rw [hL, hL1]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Pi.isUnit_iff.mp (g : ComplexGroup n).isUnit) ()))
  have hP : P ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at h0
    exact zero_ne_one h0
  let S := {z : ℂ | P.IsRoot z}ᶜ
  have hs : IsPathConnected S := (Polynomial.finite_setOfPred_isRoot hP).countable
    |>.isPathConnected_compl_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
      norm_num)
  have hz0 : (0 : ℂ) ∈ S := by simp [S, Polynomial.IsRoot, h0]
  have hz1 : (1 : ℂ) ∈ S := h1
  have hunit (z : S) : IsUnit (L z) := Pi.isUnit_iff.mpr fun _ =>
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hL z ▸ z.2))
  let f (z : S) : (⊤ : Subgroup (ComplexGroup n)) := ⟨(hunit z).unit, Subgroup.mem_top _⟩
  have hcont : Continuous f := by
    apply Continuous.subtype_mk
    apply (Units.isOpenEmbedding_val (R := MatrixAlgebra n)).isEmbedding.continuous_iff.mpr
    change Continuous (fun z : S => ↑(hunit z).unit : S → MatrixAlgebra n)
    simp only [IsUnit.unit_spec]
    exact continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hf0 : f ⟨0, hz0⟩ = 1 := by
    apply Subtype.ext
    apply Units.ext
    change ↑(hunit ⟨0, hz0⟩).unit = (1 : MatrixAlgebra n)
    simp [L]
  have hf1 : f ⟨1, hz1⟩ = g := by
    apply Subtype.ext
    apply Units.ext
    change ↑(hunit ⟨1, hz1⟩).unit = ((g : ComplexGroup n) : MatrixAlgebra n)
    rw [IsUnit.unit_spec, hL1]
  let := Subtype.preconnectedSpace hs.isConnected.isPreconnected
  exact (isPreconnected_range hcont).subset_connectedComponent ⟨⟨0, hz0⟩, hf0⟩ ⟨⟨1, hz1⟩, hf1⟩

end Matrices

end Langlands.RealReductive.UnitaryEulerPoincare
