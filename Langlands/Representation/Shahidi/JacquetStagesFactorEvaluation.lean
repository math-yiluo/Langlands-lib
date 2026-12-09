import Langlands.Representation.Parabolic.ThreeBlockRegroupingAssembly
import Langlands.Representation.Shahidi.OpenCellThreeBlock
import Langlands.Representation.Tensor.ProductFunctionals

/-!
# Factor evaluations for Jacquet induction in stages

The singleton factor is evaluated at the identity, and the two-factor
product functional uses the same order as the factor family. The outer
normalization contributes one on the Levi entries of the inner cell.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis FiniteTensor
open CuspidalSupport.LeviAdmissibility (oneBlock)

universe uF uV

section Tensor

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]

/-- In the two-slot family the indexed product form is the Jacquet product
form. -/
theorem productFunctional_pairFactorFunctional
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ) :
    productFunctional (pairFactorFunctional ℓ₁ ℓ₂) = pairFunctional ℓ₁ ℓ₂ := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  change productFunctional (pairFactorFunctional ℓ₁ ℓ₂) (PiTensorProduct.tprod ℂ v) =
    pairFunctional ℓ₁ ℓ₂ (PiTensorProduct.tprod ℂ v)
  rw [productFunctional_tprod, pairFunctional_tprod, Fin.prod_univ_two]

end Tensor

section Singleton

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {n : ℕ} (hn : 0 < n) {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GeneralLinear n F.Carrier) V)
  (hσ : letI := T.topology; IsSmooth σ)

private abbrev singletonInducing :=
  letI := T.topology
  twist (T.parabolicHalfModulus (oneBlock n hn))
    (((oneBlock n hn).blockTensor (fun _ => σ)).comp ((oneBlock n hn).leviProjection F.Carrier))

/-- The one-block induction with constant factor family evaluates to that
factor. -/
def oneBlockInductionEquiv :
    letI := T.topology
    (T.normalizedProductInduced (oneBlock n hn) (fun _ => σ)).Equiv σ :=
  letI := T.topology
  let E := T.singleBlockNormalizedProductEquiv (oneBlock n hn) rfl (fun _ => σ)
    (fun _ => hσ) ⟨0, Nat.one_pos⟩
  Representation.Equiv.mk E.toLinearEquiv (fun g => by
    have h : E.toLinearEquiv.toLinearMap.comp
        (T.normalizedProductInduced (oneBlock n hn) (fun _ => σ) g) =
        (σ ((GeneralLinear.reindex (R := F.Carrier) (finCongr (rfl : n = n))).symm g)).comp
          E.toLinearEquiv.toLinearMap := E.isIntertwining' g
    rw [reindex_finCongr_rfl, MulEquiv.refl_symm, MulEquiv.refl_apply] at h
    exact h)

set_option maxHeartbeats 600000 in
/-- Applying the sole inducing form after the singleton equivalence amounts
to applying its tensor form to the value at the identity. -/
theorem oneBlockInductionEquiv_functional_eval (ℓ : V →ₗ[ℂ] ℂ) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ f : Induction.SmoothFunctions ((oneBlock n hn).parabolic F.Carrier) (singletonInducing T hn σ),
      ℓ (oneBlockInductionEquiv T hn σ hσ f) =
        productFunctional (fun _ : Fin 1 => ℓ)
          (Induction.eval ((oneBlock n hn).parabolic F.Carrier) (singletonInducing T hn σ) f 1) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  let E := singletonEquiv (fun _ : Fin 1 => σ)
  have h : ℓ.comp E.toLinearEquiv.toLinearMap = productFunctional (fun _ : Fin 1 => ℓ) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    change ℓ (E (PiTensorProduct.tprod ℂ v)) =
      productFunctional (fun _ : Fin 1 => ℓ) (PiTensorProduct.tprod ℂ v)
    rw [singletonEquiv_tprod, productFunctional_tprod, Fin.prod_univ_one]
  intro f
  exact LinearMap.congr_fun h
    (Induction.eval ((oneBlock n hn).parabolic F.Carrier) (singletonInducing T hn σ) f 1)

end Singleton

section ProductMap

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {n : ℕ} (B : BlockShape n) {V : Fin B.length → Type uV} {W : Fin B.length → Type uV}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (V i)}
  {τ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (W i)}

set_option maxHeartbeats 600000 in
/-- The product form after a factorwise induced equivalence is the product
of the pullback forms, evaluated on the original section. -/
theorem normalizedProductInducedEquiv_functional_eval
    (E : ∀ i, (σ i).Equiv (τ i)) (ℓ : ∀ i, W i →ₗ[ℂ] ℂ)
    (g : GeneralLinear n F.Carrier) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ f : Induction.SmoothFunctions (B.parabolic F.Carrier)
        (twist (T.parabolicHalfModulus B) ((B.blockTensor σ).comp (B.leviProjection F.Carrier))),
      productFunctional ℓ (Induction.eval (B.parabolic F.Carrier)
        (twist (T.parabolicHalfModulus B) ((B.blockTensor τ).comp (B.leviProjection F.Carrier)))
        (T.normalizedProductInducedEquiv B E f) g) =
      productFunctional (fun i => (ℓ i).comp (E i).toLinearEquiv.toLinearMap)
        (Induction.eval (B.parabolic F.Carrier)
          (twist (T.parabolicHalfModulus B) ((B.blockTensor σ).comp (B.leviProjection F.Carrier)))
          f g) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro f
  let ev := Induction.eval (B.parabolic F.Carrier)
    (twist (T.parabolicHalfModulus B) ((B.blockTensor σ).comp (B.leviProjection F.Carrier))) f g
  exact productFunctional_map ℓ (fun i => (E i).toLinearEquiv.toLinearMap) ev

end ProductMap

section Modulus

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance stageModulusTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance stageModulusValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance stageModulusLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField

/-- A standard two-block cell point has determinant norm one. -/
theorem determinantNorm_twoBlockCellPoint {m n : ℕ}
    (X : Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier) :
    F.canonicalTopologicalData.determinantNorm (m + 1 + (n + 1))
      (twoBlockCellPoint F m n X) = 1 := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement F.Carrier
  exact OpenCell.determinantNorm_blockWeyl_mul_intertwiningUnipotent hϖ X

/-- A two-block Levi with both determinant norms one has half-modulus one. -/
theorem leviHalfModulus_twoBlocks_eq_one (T : F.TopologicalData) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    (g : (twoBlocks m n hm hn).Levi F.Carrier)
    (h₁ : T.determinantNorm m (g 0) = 1)
    (h₂ : T.determinantNorm n (g 1) = 1) :
    T.leviHalfModulus (twoBlocks m n hm hn) g = 1 := by
  apply (T.leviHalfModulus_eq_one _ _).mpr
  rw [T.leviModulus_twoBlocks hm hn, h₁, h₂, one_pow, one_pow, div_one]

end Modulus

end Langlands.Shahidi
