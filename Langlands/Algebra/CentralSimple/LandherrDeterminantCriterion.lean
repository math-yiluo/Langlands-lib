import Langlands.Algebra.CentralSimple.UnitaryLocalDeterminant
import Langlands.Algebra.CentralSimple.NumberFieldLandherr
import Langlands.Algebra.CentralSimple.LandherrNumberFieldNorm
import Langlands.Algebra.CentralSimple.HyperbolicLocalSolution
import Langlands.Algebra.CentralSimple.LandherrNonsplitLocal

/-! # Reduced-norm criterion for the finite places in Landherr's theorem -/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct

namespace Langlands.CentralSimple.Landherr

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root
open Langlands.Shimura.FiniteUnitary

universe u

variable (F E B : Type u) [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero F]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
  (τ : FirstKindInvolution F B)
  (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))

section Nonsplit

attribute [local instance] nonsplitAlgebra nonsplit_isScalarTower nonsplit_smulCommClass

variable (K : Type u) [Field K] [Algebra F K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Fact (¬ IsSquare (algebraMap F K (skewSq F E)))]

local notation "L" => nonsplitField F E K
local notation "d" => reducedDegree E B
local notation "M" => Matrix (Fin d) (Fin d) L
local notation "c" => nonsplitConjInvolution F E K
local notation "θ" => matrixTranspose c d

include hτ in
/-- At a nonsplit nonarchimedean place with unitary splitting, a symmetric
unit whose relative reduced norm is a quadratic norm is a unitary product. -/
theorem exists_mul_involution_of_local_norm (hS : UnitaryInvolutionSplitting K)
    (y : (K ⊗[F] B)ˣ) (hy : τ.baseChange K (y : K ⊗[F] B) = y)
    (hn : ∃ z : E ⊗[F] K, relNorm F E B K y = z * centerConj F E K z) :
    ∃ x : (K ⊗[F] B)ˣ, (y : K ⊗[F] B) = x * τ.baseChange K x := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have := nonsplit_isQuadratic F E K
  have := nonsplit_isSeparable F E K
  have hbar (z : L) : (fieldInvolution K L).bar z = c z := by
    change conjugation K L z = nonsplitConj F E K z
    rw [conjugation_unique K L (nonsplitConj F E K) (nonsplitConj_ne_one F E K)]
  obtain ⟨e, H, hh, he⟩ := exists_nonsplit_chart F E B K τ hτ hS
  let ψ : K ⊗[F] B ≃+* M := (nonsplitEquiv F E B K).toRingEquiv.trans e.toRingEquiv
  have hψ (z : K ⊗[F] B) : ψ z = e (nonsplitEquiv F E B K z) := rfl
  have hτψ (z : K ⊗[F] B) :
      ψ (τ.baseChange K z) = (↑H⁻¹ : M) * θ (ψ z) * (H : M) := by
    rw [hψ, hψ, ← nonsplitInvolution_equiv, he]
    rfl
  have hdet (z : K ⊗[F] B) :
      nonsplitCenterEquiv F E K (relNorm F E B K z) = (ψ z).det := by
    rw [nonsplitCenterEquiv_relNorm, reducedNorm_eq_chart_det E B e, hψ]
  obtain ⟨z, hz⟩ := hn
  let b := nonsplitCenterEquiv F E K z
  have hnorm : (ψ y).det = b * c b := by
    rw [← hdet, hz, map_mul, nonsplitCenterEquiv_centerConj]
    rfl
  let Y : Mˣ := Units.map ψ.toMonoidHom y
  let G := H * Y
  have hY : (H : M) * (Y : M) = θ (Y : M) * (H : M) := by
    change (H : M) * ψ y = θ (ψ y) * (H : M)
    nth_rw 1 [← hy, hτψ]
    simp only [← mul_assoc, Units.mul_inv, one_mul]
  have hH : θ (H : M) = H := hh
  have hG : θ (G : M) = G := by
    rw [Units.val_mul, Langlands.Shimura.AlgebraInvolution.apply_mul, hH, ← hY]
  have hdetG : c b * b * (H : M).det = (G : M).det := by
    change _ = ((H : M) * ψ y).det
    rw [Matrix.det_mul, hnorm]
    ring
  obtain ⟨P, hP⟩ := UnitaryLocalWitt.exists_congruence_of_det_ratio_norm
    c hbar G H hG hH hdetG
  let p : (K ⊗[F] B)ˣ := Units.map ψ.symm.toMonoidHom P
  have hp : ψ (p : K ⊗[F] B) = (P : M) := ψ.apply_symm_apply _
  let x := involutionUnit (τ.baseChange K) p
  refine ⟨x, ψ.injective ?_⟩
  rw [map_mul, show (x : K ⊗[F] B) = τ.baseChange K p from rfl,
    FirstKindInvolution.apply_apply, hτψ, hp]
  change (Y : M) = (↑H⁻¹ : M) * θ (P : M) * (H : M) * (P : M)
  rw [mul_assoc (↑H⁻¹ : M), mul_assoc (↑H⁻¹ : M), hP,
    Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul]

end Nonsplit

include hτ in
/-- For a number-field involution of the second kind, real factorizations
and finite local quadratic-norm determinants imply global congruence. -/
theorem numberFieldLandherr_of_finiteNorm [NumberField F]
    (y : Bˣ) (hy : τ (y : B) = y)
    (hinf : ∀ v : InfinitePlace F, ∃ x : (v.Completion ⊗[F] B)ˣ,
      (1 : v.Completion) ⊗ₜ[F] (y : B) = x * τ.baseChange v.Completion x)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 F), ∃ z : E ⊗[F] v.adicCompletion F,
      relNorm F E B (v.adicCompletion F) ((1 : v.adicCompletion F) ⊗ₜ[F] (y : B)) =
        z * centerConj F E (v.adicCompletion F) z) :
    ∃ x : Bˣ, (y : B) = x * τ x := by
  apply numberFieldLandherr F E B τ hτ y hy
  intro v
  rcases v with v | v
  · exact hinf v
  · let K := v.adicCompletion F
    by_cases h : IsSquare (algebraMap F K (skewSq F E))
    · exact exists_eq_mul_baseChange_of_isSquare F E τ hτ K h y hy
    · letI := Global.FiniteCompletion.valuativeRel v
      letI := Global.FiniteCompletion.isNonarchimedeanLocalField v
      letI : Fact (¬ IsSquare (algebraMap F K (skewSq F E))) := ⟨h⟩
      let w := Units.map
        (Algebra.TensorProduct.includeRight : B →ₐ[F] K ⊗[F] B).toMonoidHom y
      have hw : (w : K ⊗[F] B) = (1 : K) ⊗ₜ[F] (y : B) := rfl
      exact exists_mul_involution_of_local_norm F E B τ hτ K
        (finiteCompletion_unitaryInvolutionSplitting v) w
        (by rw [hw, FirstKindInvolution.baseChange_tmul, hy]) (hfin v)

end Langlands.CentralSimple.Landherr
