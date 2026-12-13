import Langlands.Representation.RealReductive.CartanLeviQuotientIntegral
import Langlands.Representation.RealReductive.CartanLeviOrbitCoordinates
import Langlands.Representation.RealReductive.CartanNilradicalLangRegular
import Langlands.Representation.RealReductive.ParabolicNilradicalLangInjective
import Langlands.HarmonicAnalysis.Distribution.RenardHeckeCompactHaar
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-!
# Bochner orbital integrals in Levi coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup
open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

local notation "H" => R.cartanSubgroup 𝔥
local notation "L₀" => P.leviGroup.zeroGroup
local notation "T" => P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)
local notation "N" => P.nilradicalSubgroup
local notation "K" => R.maximalCompact
local notation "ιN" => Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup
local notation "ιK" => Subgroup.inclusion R.maximalCompact_le_zeroGroup

/-- **Bochner reduction of the Cartan orbital integral.** The integrability of the Cartan
orbit function implies the integrability of the Levi orbit function of the constant term
slice. The coefficient is the quotient measure normalization times `exp(ρ(Y))` divided by
the nilradical Lang Jacobian at `h⁻¹`. -/
theorem exists_cartanOrbitalIntegral_levi_reduction
    (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient H)) (hν : IsCompatible H μ μH ν)
    (μL : Measure L₀) [μL.IsHaarMeasure]
    (μT : Measure T) [μT.IsHaarMeasure] [IsMulRightInvariant μT]
    (νL : Measure (LeftQuotient T)) (hνL : IsCompatible T μL μT νL)
    [MeasurableSpace N] [BorelSpace N] (μN : Measure N) [μN.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧
      ∀ f : R.zeroGroup → ℂ, Continuous f →
      ∀ h : H, (∀ α ∈ Φ, ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) ≠ 1) →
      ∀ (t : T) (Y : P.splitZeroPart),
        ((P.leviZeroToSlice (t : L₀) * P.splitZeroExp Y : P.leviSlice) : R.zeroGroup) =
          (h : R.zeroGroup) →
        Integrable (centralizingOrbitFunction H (h : R.zeroGroup) f) ν →
        let u := fun m : L₀ =>
          P.constantTerm μN (R.conjugationAverage f) (P.leviZeroToSlice m * P.splitZeroExp Y)
        let D := P.nilradicalLangJacobian
          (P.leviSliceToLevi (P.leviZeroToSlice (t : L₀) * P.splitZeroExp Y))⁻¹
        Integrable (centralizingOrbitFunction T (t : L₀) u) νL ∧
          cartanOrbitalIntegral 𝔥 ν (h : R.zeroGroup) f =
            (c * Real.exp (P.rho (Y : P.splitPart)) / D) •
              cartanOrbitalIntegral (P.leviCartan 𝔥) νL (t : L₀) u := by
  obtain ⟨C, hC₀, hCtop, _, hFubini⟩ :=
    P.exists_lintegral_integral_cartanLeviQuotient h𝔥 hSplit μ μH ν hν μL μT νL hνL μN
  refine ⟨C.toReal, ENNReal.toReal_pos hC₀ hCtop, ?_⟩
  intro f hf h hreg t Y htY hInt u D
  let κ := R.maximalCompactHaar
  let z₀ := P.leviSliceToLevi (P.leviZeroToSlice (t : L₀) * P.splitZeroExp Y)
  let z := z₀⁻¹
  let Ψ := P.cartanLeviQuotientMap h𝔥 hSplit
  let g := centralizingOrbitFunction H (h : R.zeroGroup) f
  let gT := centralizingOrbitFunction T (t : L₀) u
  let F (q : LeftQuotient T) (n : N) (k : K) :=
    centralizingOrbitFunction T (t : L₀)
      (fun m : L₀ => f (ιK k * (ιN n *
        ((P.leviZeroToSlice m * P.splitZeroExp Y : P.leviSlice) : R.zeroGroup)) *
        (ιK k)⁻¹)) q
  let E := Real.exp (P.rho (Y : P.splitPart))
  have hinj : Function.Injective (P.nilradicalLangLinear z) :=
    P.injective_nilradicalLangLinear_inv_of_rootCharacter_ne_one h𝔥 hSplit hΦ h hreg z₀
      (congrArg (fun x : R.zeroGroup => (x : G)) htY)
  have hD : 0 < D := P.nilradicalLangJacobian_pos_of_injective z hinj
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
      (∫ n, ∫ k, F q n k ∂κ ∂μN) = D • ∫ n, ∫ k, g (Ψ (q, (n, k))) ∂κ ∂μN := by
    obtain ⟨m, rfl⟩ := Quotient.exists_rep q
    let l : P.leviSubgroup := m
    let zl := l⁻¹ * z * l
    let A (n : N) (k : K) := F (leftQuotientMap T m) n k
    let B (n : N) (k : K) := g (Ψ (leftQuotientMap T m, (n, k)))
    have hpt (n : N) (k : K) : B n⁻¹ k⁻¹ = A (P.nilradicalLangMap zl n)⁻¹ k := by
      simpa only [A, B, F, g, Ψ, zl, z, z₀, l, inv_inv] using
        (P.centralizingOrbitFunction_cartanLeviQuotientMap h𝔥 hSplit h t Y htY f m n⁻¹ k⁻¹)
    have hinjl := (P.injective_nilradicalLangLinear_conj_iff l z).mpr hinj
    change (∫ n, ∫ k, A n k ∂κ ∂μN) = D • ∫ n, ∫ k, B n k ∂κ ∂μN
    calc
      _ = ∫ n, ∫ k, A n⁻¹ k ∂κ ∂μN :=
        (integral_inv_eq_self (fun n => ∫ k, A n k ∂κ) μN).symm
      _ = D • ∫ n, ∫ k, A (P.nilradicalLangMap zl n)⁻¹ k ∂κ ∂μN := by
        simpa only [zl, P.nilradicalLangJacobian_conj l z] using
          (P.integral_nilradicalLangSubstitution_of_injective μN zl hinjl
            (fun n => ∫ k, A n⁻¹ k ∂κ))
      _ = D • ∫ n, ∫ k, B n⁻¹ k⁻¹ ∂κ ∂μN := by simp only [hpt]
      _ = _ := congrArg (D • ·)
        ((integral_congr_ae (Filter.Eventually.of_forall
            fun n => integral_inv_eq_self (B n⁻¹) κ)).trans
          (integral_inv_eq_self (fun n => ∫ k, B n k ∂κ) μN))
  have hslice (q : LeftQuotient T) : (∫ n, ∫ k, F q n k ∂κ ∂μN) = E • gT q := by
    by_cases hT : T ≤ Subgroup.centralizer {(t : L₀)}
    · obtain ⟨m, rfl⟩ := Quotient.exists_rep q
      simp only [F, gT, centralizingOrbitFunction_mk hT]
      let a := m⁻¹ * (t : L₀) * m
      let b := P.leviZeroToSlice a * P.splitZeroExp Y
      have hcoord : P.splitCoord (P.leviSliceToLevi b) = (Y : P.splitPart) :=
        P.splitCoord_mul_splitPartExp (m := (a : P.leviSubgroup)) ⟨(a : P.leviSubgroup).2, a.2⟩
          (Y : P.splitPart)
      change (∫ n, R.conjugationAverage f (ιN n * (b : R.zeroGroup)) ∂μN) =
        E • P.constantTerm μN (R.conjugationAverage f) b
      change _ = (Real.exp (P.rho (Y : P.splitPart)) : ℂ) *
        ((Real.exp (-P.rho (P.splitCoord (P.leviSliceToLevi b))) : ℂ) *
          ∫ n, R.conjugationAverage f (ιN n * (b : R.zeroGroup)) ∂μN)
      rw [hcoord, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, Complex.ofReal_one, one_mul]
    · simp [F, gT, centralizingOrbitFunction, hT]
  have hratio (q : LeftQuotient T) :
      (∫ n, ∫ k, g (Ψ (q, (n, k))) ∂κ ∂μN) = (E / D) • gT q := by
    calc
      _ = D⁻¹ • (D • ∫ n, ∫ k, g (Ψ (q, (n, k))) ∂κ ∂μN) := by
        rw [smul_smul, inv_mul_cancel₀ hD.ne', one_smul]
      _ = _ := by rw [← hinner q, hslice q, smul_smul, div_eq_inv_mul]
  obtain ⟨hI, heq⟩ := hFubini g (continuous_centralizingOrbitFunction hf) hInt
  have hcoef : 0 < E / D := div_pos (Real.exp_pos _) hD
  change Integrable gT νL ∧ (∫ q, g q ∂ν) = (C.toReal * E / D) • ∫ q, gT q ∂νL
  refine ⟨(integrable_fun_smul_iff hcoef.ne' gT).mp
    (hI.congr (Filter.Eventually.of_forall hratio)), ?_⟩
  rw [heq, integral_congr_ae (Filter.Eventually.of_forall hratio), integral_smul, smul_smul,
    mul_div_assoc]

end Langlands.RealReductive.ParabolicPair
