import Langlands.Representation.RealReductive.CompactCartanReflectionWeylAction
import Langlands.Representation.RealReductive.CompactCartanTranslationSpectrum
import Langlands.Representation.RealReductive.CompactLieTraceCasimir
import Langlands.Representation.RealReductive.EllipticCartanRootAlgebra

/-! # Coroot evaluation and reflection on a compact Cartan -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

open private rootPairing_self_pos from
  Langlands.Representation.RealReductive.CompactCartanRhoDominance
open private exists_int_of_lie_eq_smul from
  Langlands.Representation.RealReductive.CartanRootMultiplicity
open private exists_isSl2Triple_ellipticCartan lie_normalizedCartanCoroot from
  Langlands.Representation.RealReductive.EllipticCartanRootAlgebra

/-- Real evaluation on the coroot with normalization `α(α∨) = 2`. -/
def compactCartanCorootEvaluation (α : 𝔱 →ₗ[ℝ] ℂ) : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ :=
  (2 / R.rootPairing 𝔱 α α) • R.rootPairingLeft α

theorem compactCartanCorootEvaluation_apply (α ν : 𝔱 →ₗ[ℝ] ℂ) :
    R.compactCartanCorootEvaluation α ν =
      (2 / R.rootPairing 𝔱 α α) * R.rootPairing 𝔱 ν α :=
  rfl

theorem compactCartanCorootEvaluation_self (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔱 α) :
    R.compactCartanCorootEvaluation α α = 2 := by
  rw [R.compactCartanCorootEvaluation_apply, div_mul_cancel₀ _ (rootPairing_self_pos R h𝔱 hα).ne']

theorem compactCartanCorootEvaluation_eq_re_normalized (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔱 α) (ν : 𝔱 →ₗ[ℝ] ℂ) :
    R.compactCartanCorootEvaluation α ν =
      ((2 / α (R.corootVector 𝔱 α)) * ν (R.corootVector 𝔱 α)).re := by
  let H := R.corootVector 𝔱 α
  have hpos : 0 < (α H).im := rootPairing_self_pos R h𝔱 hα
  have hne : α H ≠ 0 := fun h => hpos.ne' (by simp [h])
  have hre : (α H).re = 0 := (compactCartanRootNegation R 𝔱 h𝔱 α hα).1 H
  have hcoef : (2 : ℂ) / α H = -((2 / (α H).im : ℝ) : ℂ) * Complex.I := by
    apply (div_eq_iff hne).mpr
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im, div_mul_cancel₀ _ hpos.ne']
    · simp [Complex.mul_re, Complex.mul_im, hre]
  rw [R.compactCartanCorootEvaluation_apply]
  change (2 / (α H).im) * (ν H).im = (((2 : ℂ) / α H) * ν H).re
  rw [hcoef]
  simp [Complex.mul_re, Complex.mul_im]

/-- Cartan integers are obtained from the finite-dimensional adjoint
representation of the coroot `sl₂` triple. -/
theorem exists_int_compactCartanCorootEvaluation_of_isRoot (hI : R.IsInnerType)
    (h𝔱 : R.IsCompactCartan 𝔱) {α β : 𝔱 →ₗ[ℝ] ℂ}
    (hα : R.IsRoot 𝔱 α) (hβ : R.IsRoot 𝔱 β) :
    ∃ n : ℤ, R.compactCartanCorootEvaluation α β = (n : ℝ) := by
  obtain ⟨E, _, F, _, hsl⟩ := exists_isSl2Triple_ellipticCartan R hI h𝔱.isEllipticCartan hα
  obtain ⟨Y, hY, hY₀⟩ := (R.rootSpace 𝔱 β).ne_bot_iff.mp hβ.2
  obtain ⟨n, hn⟩ := exists_int_of_lie_eq_smul R hsl hY₀ (lie_normalizedCartanCoroot R hY)
  exact ⟨n, by rw [R.compactCartanCorootEvaluation_eq_re_normalized h𝔱 hα, hn, Complex.intCast_re]⟩

/-- The coroot reflection on forms on a compact Cartan. -/
def compactCartanReflectWeight (α : 𝔱 →ₗ[ℝ] ℂ) : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℝ] (𝔱 →ₗ[ℝ] ℂ) :=
  LinearMap.id - (R.compactCartanCorootEvaluation α).smulRight α

theorem compactCartanReflectWeight_apply (α β : 𝔱 →ₗ[ℝ] ℂ) :
    R.compactCartanReflectWeight α β = β - R.compactCartanCorootEvaluation α β • α :=
  rfl

theorem compactCartanReflectWeight_self (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔱 α) : R.compactCartanReflectWeight α α = -α := by
  rw [R.compactCartanReflectWeight_apply, R.compactCartanCorootEvaluation_self h𝔱 hα, two_smul]
  abel

theorem compactCartanCorootEvaluation_reflectWeight (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔱 α) (β : 𝔱 →ₗ[ℝ] ℂ) :
    R.compactCartanCorootEvaluation α (R.compactCartanReflectWeight α β) =
      -(R.compactCartanCorootEvaluation α β) := by
  rw [R.compactCartanReflectWeight_apply, map_sub, map_smul,
    R.compactCartanCorootEvaluation_self h𝔱 hα, smul_eq_mul]
  ring

theorem compactCartanReflectWeight_involutive (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔱 α) :
    Function.Involutive (R.compactCartanReflectWeight α) := by
  intro β
  rw [R.compactCartanReflectWeight_apply α (R.compactCartanReflectWeight α β),
    R.compactCartanCorootEvaluation_reflectWeight h𝔱 hα, neg_smul,
    R.compactCartanReflectWeight_apply, sub_neg_eq_add, sub_add_cancel]

/-- A compact-root reflection preserves the full root set and the compact
root subset, by the adjoint action of its compact representative. -/
theorem isRoot_and_isCompactRoot_reflectWeight (hI : R.IsInnerType)
    (h𝔱 : R.IsCompactCartan 𝔱) {α β : 𝔱 →ₗ[ℝ] ℂ}
    (hα : R.IsCompactRoot 𝔱 α) (hβ : R.IsRoot 𝔱 β) :
    R.IsRoot 𝔱 (R.compactCartanReflectWeight α β) ∧
      (R.IsCompactRoot 𝔱 β → R.IsCompactRoot 𝔱 (R.compactCartanReflectWeight α β)) := by
  have hαi : R.IsImaginaryCartanRoot 𝔱 α :=
    ⟨hα.1, (compactCartanRootNegation R 𝔱 h𝔱 α hα.1).1⟩
  have hβre := (compactCartanRootNegation R 𝔱 h𝔱 β hβ).1
  obtain ⟨X, Y, hXY, _⟩ := R.exists_isCompactCartanRootPlane h𝔱.1 hαi hα
  let n := R.compactCartanRootReflectionNormalizer hI h𝔱.isThetaStableCartan hαi hXY
  let hg := conjSubalgebra_eq_of_mem_normalizer hI h𝔱.isThetaStableCartan n.property
  have hn (Z : 𝔱) : R.adjoint (n : G) Z = (R.rootReflection 𝔱 α Z : R.lieAlgebra) :=
    R.adjoint_compactCartanRootReflectionRepresentative h𝔱.1 hαi hXY Z
  have he : R.cartanRootTransport hg β = R.compactCartanReflectWeight α β := by
    ext Z
    rw [R.cartanRootTransport_apply, cartanAdjointInv_eq_rootReflection hI h𝔱.isThetaStableCartan
      (rootPairing_self_pos R h𝔱 hα.1).ne' hn, R.rootReflection_apply, map_sub, map_smul,
      R.compactCartanReflectWeight_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    apply congrArg ((β Z) - ·)
    apply Complex.ext
    · simp [Complex.real_smul, Complex.mul_re, hβre, hαi.2]
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, R.compactCartanCorootEvaluation_apply, rootPairing]
      ring
  rw [← he]
  have hr : R.IsCartanRoot 𝔱 (R.cartanRootTransport hg β) :=
    (isCartanRoot_transport_iff hg β).mpr hβ
  refine ⟨hr, fun hβc => ⟨hr, ?_⟩⟩
  have hk : (n : G) ∈ R.maximalCompact :=
    R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem _ hXY.1)
  intro Z hZ
  have hZ' := hβc.2 (complexAdjoint_inv_mem_cartanRootSpace hg hZ)
  apply R.mem_kAlgebra_iff_complexLieCartan.mpr
  rw [← R.complexAdjoint_complexAdjoint_inv (n : G) Z, R.complexLieCartan_adjoint,
    (R.mem_maximalCompact (n : G)).mp hk, R.mem_kAlgebra_iff_complexLieCartan.mp hZ']

end Langlands.RealReductive.RealReductiveGroup
