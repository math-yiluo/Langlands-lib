import Langlands.Representation.RealReductive.InvariantIntegralLeviReductionNormStatement
import Langlands.Representation.RealReductive.CartanLeviQuotientIntegral
import Langlands.Representation.RealReductive.CartanLeviOrbitCoordinates
import Langlands.Representation.RealReductive.CartanNilradicalLangRegular
import Langlands.Representation.RealReductive.ParabolicNilradicalLangInjective
import Langlands.HarmonicAnalysis.Distribution.RenardHeckeCompactHaar
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-!
# Proof of the nonnegative Levi reduction formula
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup
open Langlands.LinearLieGroup
open scoped ENNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v

theorem invariantIntegralLeviReductionNorm : InvariantIntegralLeviReductionNormStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R 𝔥 h𝔥 P hSplit Φ hΦ μ _ μH _ _ ν hν μL _ μT _ _ νL hνL _ _ μN _
  obtain ⟨C, hC₀, hCtop, hTonelli, _⟩ :=
    P.exists_lintegral_integral_cartanLeviQuotient h𝔥 hSplit μ μH ν hν μL μT νL hνL μN
  refine ⟨C.toReal, ENNReal.toReal_pos hC₀ hCtop, ?_⟩
  intro f hf h hreg t Y htY
  let H := R.cartanSubgroup 𝔥
  let L₀ := P.leviGroup.zeroGroup
  let T := P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)
  let N := P.nilradicalSubgroup
  let K := R.maximalCompact
  let κ := R.maximalCompactHaar
  let z₀ := P.leviSliceToLevi (P.leviZeroToSlice (t : L₀) * P.splitZeroExp Y)
  let z := z₀⁻¹
  let D := P.nilradicalLangJacobian z
  let J := ENNReal.ofReal D
  let Ψ := P.cartanLeviQuotientMap h𝔥 hSplit
  let g := centralizingOrbitFunction H (h : R.zeroGroup) f
  let F (q : LeftQuotient T) (n : N) (k : K) :=
    centralizingOrbitFunction T (t : L₀)
      (fun m : L₀ => f (Subgroup.inclusion R.maximalCompact_le_zeroGroup k *
        (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n *
          ((P.leviZeroToSlice m * P.splitZeroExp Y : P.leviSlice) : R.zeroGroup)) *
        (Subgroup.inclusion R.maximalCompact_le_zeroGroup k)⁻¹)) q
  have hinj : Function.Injective (P.nilradicalLangLinear z) :=
    P.injective_nilradicalLangLinear_inv_of_rootCharacter_ne_one h𝔥 hSplit hΦ h hreg z₀
      (congrArg (fun x : R.zeroGroup => (x : G)) htY)
  have hD : 0 < D := P.nilradicalLangJacobian_pos_of_injective z hinj
  have hC : ENNReal.ofReal (C.toReal / D) * J = C := by
    change ENNReal.ofReal (C.toReal / D) * ENNReal.ofReal D = C
    rw [← ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg hD.le),
      div_mul_cancel₀ _ hD.ne', ENNReal.ofReal_toReal hCtop]
  have : T2Space G := R.t2Space
  have := R.secondCountableTopology
  have : SecondCountableTopology N :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  have : LocallyCompactSpace N :=
    P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  have : μN.IsMulRightInvariant := P.isMulRightInvariant_nilradical μN
  have : μN.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μN
  have : κ.IsInvInvariant :=
    Langlands.HarmonicAnalysis.Distribution.RenardHecke.isInvInvariant_of_compact κ
  have hinner (q : LeftQuotient T) :
      (∫⁻ n, ∫⁻ k, ‖F q n k‖ₑ ∂κ ∂μN) =
        J * ∫⁻ n, ∫⁻ k, ‖g (Ψ (q, (n, k)))‖ₑ ∂κ ∂μN := by
    obtain ⟨m, rfl⟩ := Quotient.exists_rep q
    let l : P.leviSubgroup := m
    let zl := l⁻¹ * z * l
    let A (n : N) (k : K) := ‖F (leftQuotientMap T m) n k‖ₑ
    let B (n : N) (k : K) := ‖g (Ψ (leftQuotientMap T m, (n, k)))‖ₑ
    have hpt (n : N) (k : K) : B n⁻¹ k⁻¹ = A (P.nilradicalLangMap zl n)⁻¹ k := by
      simpa only [A, B, F, g, Ψ, zl, z, z₀, l, inv_inv] using
        congrArg (fun y : ℂ => ‖y‖ₑ)
          (P.centralizingOrbitFunction_cartanLeviQuotientMap h𝔥 hSplit h t Y htY f m n⁻¹ k⁻¹)
    have hinjl := (P.injective_nilradicalLangLinear_conj_iff l z).mpr hinj
    change (∫⁻ n, ∫⁻ k, A n k ∂κ ∂μN) = J * ∫⁻ n, ∫⁻ k, B n k ∂κ ∂μN
    calc
      _ = ∫⁻ n, ∫⁻ k, A n⁻¹ k ∂κ ∂μN :=
        (lintegral_inv_eq_self (μ := μN) (fun n => ∫⁻ k, A n k ∂κ)).symm
      _ = J * ∫⁻ n, ∫⁻ k, A (P.nilradicalLangMap zl n)⁻¹ k ∂κ ∂μN := by
        simpa only [zl, P.nilradicalLangJacobian_conj l z] using
          (P.lintegral_nilradicalLangSubstitution_of_injective μN zl hinjl
            (fun n => ∫⁻ k, A n⁻¹ k ∂κ))
      _ = J * ∫⁻ n, ∫⁻ k, B n⁻¹ k⁻¹ ∂κ ∂μN := by simp only [hpt]
      _ = _ := congrArg (J * ·)
        ((lintegral_congr fun n => lintegral_inv_eq_self (μ := κ) (B n⁻¹)).trans
          (lintegral_inv_eq_self (μ := μN) (fun n => ∫⁻ k, B n k ∂κ)))
  change (∫⁻ q, ‖g q‖ₑ ∂ν) = ENNReal.ofReal (C.toReal / D) *
    ∫⁻ q, ∫⁻ n, ∫⁻ k, ‖F q n k‖ₑ ∂κ ∂μN ∂νL
  calc
    _ = C * ∫⁻ q, ∫⁻ n, ∫⁻ k, ‖g (Ψ (q, (n, k)))‖ₑ ∂κ ∂μN ∂νL :=
      hTonelli _ (continuous_enorm.comp (continuous_centralizingOrbitFunction hf)).measurable
    _ = _ := by
      simp_rw [hinner]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, hC]

end Langlands.RealReductive
