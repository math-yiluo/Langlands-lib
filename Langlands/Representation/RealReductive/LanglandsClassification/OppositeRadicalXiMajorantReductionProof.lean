import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalXiMajorantReduction
import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.Bridge.ZeroLeviInnerType
import Langlands.Representation.RealReductive.LeviInnerType
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.LeviWeylDiscriminant
import Langlands.Representation.RealReductive.InductionMultiplication
import Langlands.Representation.RealReductive.SphericalXiLogComparison

/-!
# The uniform majorant on the opposite radical from its integrability

For `g ∈ G` and `x ∈ G`, the Harish-Chandra majorant
`f(x) = exp (-(η + ρ)(H_P(x))) Ξ_M(m_P(x))` satisfies `f(g x) ≤ c(s') f(x)`, where `s'` is the
`Z_G(A) N`-component of `g k` for the `K`-component `k` of `x`. For `g` in a compact set these
`s'` stay in a compact set, so `c(s')` is bounded and a constant multiple of `f` majorizes all
left translates.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped Pointwise
open Langlands.LinearLieGroup

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup.IwasawaCoordinates

/-- The translation modulus `iwasawaLogModulus` is bounded on compact sets. -/
theorem exists_iwasawaLogModulus_le_of_isCompact
    {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates) {ω : Set G} (hω : IsCompact ω) :
    ∃ B : ℝ, ∀ y ∈ ω, d.iwasawaLogModulus y ≤ B := by
  have hc : Continuous fun g : G => |d.rho (d.projection g)| :=
    (d.rho.continuous_of_finiteDimensional.comp d.continuous_projection).abs
  obtain ⟨B, hB⟩ :=
    (R.isCompact_maximalCompact.mul hω).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B, fun y hy => ciSup_le fun k => ?_⟩
  simpa only [Real.norm_eq_abs, abs_abs] using hB _ (Set.mul_mem_mul k.2 hy)

end RealReductiveGroup.IwasawaCoordinates

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The `Z_G(A) N`-component of `g x` is that of `g k` times that of `x`, up to a left factor in
`K ∩ M`, where `k` is the `K`-component of `x`. -/
theorem exists_inducingPart_mul_eq (g x : G) :
    ∃ m₀ : P.inducingSubgroup, (m₀ : G) ∈ P.zeroLeviSubgroup ∧ (m₀ : G) ∈ R.maximalCompact ∧
      P.inducingPart (g * x) = m₀ * P.inducingPart (g * P.compactPart x) * P.inducingPart x := by
  have hx := P.compactPart_mul_inducingPart x
  have hgk := P.compactPart_mul_inducingPart (g * P.compactPart x)
  have hgx := P.compactPart_mul_inducingPart (g * x)
  let m₀ : P.inducingSubgroup :=
    P.inducingPart (g * x) * (P.inducingPart (g * P.compactPart x) * P.inducingPart x)⁻¹
  have e : (m₀ : G) =
      (((P.compactPart (g * x))⁻¹ * P.compactPart (g * P.compactPart x) : R.maximalCompact) : G) := by
    have hprod : ((P.compactPart (g * x) : R.maximalCompact) : G) * P.inducingPart (g * x) =
        ((P.compactPart (g * P.compactPart x) : R.maximalCompact) : G) *
          P.inducingPart (g * P.compactPart x) * P.inducingPart x := by
      rw [hgx, hgk, mul_assoc, hx]
    simp only [m₀, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [eq_inv_mul_of_mul_eq hprod]
    group
  have hK : (m₀ : G) ∈ R.maximalCompact := e ▸ Subtype.property _
  refine ⟨m₀, P.mem_zeroLeviSubgroup_of_mem_inducing hK m₀.2, hK, ?_⟩
  rw [mul_assoc]
  exact (inv_mul_cancel_right _ _).symm

/-- **Left translation of the Harish-Chandra majorant.** With `s'` the `Z_G(A) N`-component of
`g k` for the `K`-component `k` of `x`,
`f(g x) ≤ exp (-(η + ρ)(H(s'))) · exp (iwasawaLogModulus (m(s')⁻¹)) · f(x)`. -/
theorem xiMajorant_mul_le (hM : P.zeroLevi.IsInnerType) (d : P.zeroLevi.IwasawaCoordinates)
    (η : Module.Dual ℝ P.splitPart) (g x : G) :
    Real.exp (-((η + P.rho) (P.splitCoord (P.inducingLevi (P.inducingPart (g * x)))))) *
        RealReductiveGroup.sphericalXi d
          (P.zeroLeviPart (P.inducingLevi (P.inducingPart (g * x)))) ≤
      Real.exp (-((η + P.rho)
          (P.splitCoord (P.inducingLevi (P.inducingPart (g * P.compactPart x)))))) *
        Real.exp (d.iwasawaLogModulus
          (P.zeroLeviPart (P.inducingLevi (P.inducingPart (g * P.compactPart x))))⁻¹) *
        (Real.exp (-((η + P.rho) (P.splitCoord (P.inducingLevi (P.inducingPart x))))) *
          RealReductiveGroup.sphericalXi d
            (P.zeroLeviPart (P.inducingLevi (P.inducingPart x)))) := by
  obtain ⟨m₀, hm₀M, hm₀K, h⟩ := P.exists_inducingPart_mul_eq g x
  have hL : P.inducingLevi m₀ = ⟨m₀, hm₀M.1⟩ :=
    Subtype.ext (P.inducingLevi_eq hm₀M.1 P.nilradicalSubgroup.one_mem (mul_one _))
  have hz₀ : P.zeroLeviPart (P.inducingLevi m₀) = ⟨m₀, hm₀M⟩ := by
    rw [hL]
    exact P.zeroLeviPart_of_mem ⟨m₀, hm₀M⟩
  have hK₀ : (⟨m₀, hm₀M⟩ : P.zeroLeviSubgroup) ∈ P.zeroLevi.maximalCompact := by
    rw [P.zeroLevi_maximalCompact]
    exact hm₀K
  set s' := P.inducingPart (g * P.compactPart x)
  set s := P.inducingPart x
  set m' := P.zeroLeviPart (P.inducingLevi s')
  set m := P.zeroLeviPart (P.inducingLevi s)
  have hΞ₀ : RealReductiveGroup.sphericalXi d (⟨m₀, hm₀M⟩ * m' * m) =
      RealReductiveGroup.sphericalXi d (m' * m) := by
    rw [mul_assoc]
    exact RealReductiveGroup.sphericalXi_compact_mul d ⟨_, hK₀⟩ (m' * m)
  have hΞ : RealReductiveGroup.sphericalXi d (m' * m) ≤
      Real.exp (d.iwasawaLogModulus m'⁻¹) * RealReductiveGroup.sphericalXi d m := by
    have hlog := (abs_le.mp (d.abs_log_sphericalXi_mul_left_sub_le hM m' m)).2
    have h1 := RealReductiveGroup.sphericalXi_pos d (m' * m)
    have h2 := RealReductiveGroup.sphericalXi_pos d m
    rw [← Real.exp_log h1, ← Real.exp_log h2, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [h, map_mul, map_mul, P.splitCoord_mul, P.splitCoord_mul,
    P.splitCoord_inducingLevi_of_mem hm₀M, zero_add, map_mul, map_mul, hz₀, hΞ₀, map_add,
    neg_add, Real.exp_add]
  calc Real.exp (-((η + P.rho) (P.splitCoord (P.inducingLevi s')))) *
          Real.exp (-((η + P.rho) (P.splitCoord (P.inducingLevi s)))) *
          RealReductiveGroup.sphericalXi d (m' * m)
      ≤ Real.exp (-((η + P.rho) (P.splitCoord (P.inducingLevi s')))) *
          Real.exp (-((η + P.rho) (P.splitCoord (P.inducingLevi s)))) *
          (Real.exp (d.iwasawaLogModulus m'⁻¹) * RealReductiveGroup.sphericalXi d m) := by
        gcongr
    _ = _ := by ring

end ParabolicPair

/-- **The uniform majorant on the opposite radical from its integrability.** -/
theorem oppositeRadicalXiMajorantReduction (R : RealReductiveGroup 𝔸 G) :
    OppositeRadicalXiMajorantReductionStatement R := by
  intro hInt hR P d η hη N μ hμ C hC
  have hM : P.zeroLevi.IsInnerType :=
    P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement hR)
  let W : Set G := (R.maximalCompact : Set G) * C * (R.maximalCompact : Set G)
  have hW : IsCompact W :=
    (R.isCompact_maximalCompact.mul hC).mul R.isCompact_maximalCompact
  let T : Set P.inducingSubgroup := Subtype.val ⁻¹' W
  have hT : IsCompact T :=
    P.isClosed_inducingSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage hW
  have hmem : ∀ g ∈ C, ∀ k : R.maximalCompact, P.inducingPart (g * k) ∈ T := by
    intro g hg k
    have e : (P.inducingPart (g * k) : G) =
        (((P.compactPart (g * k))⁻¹ : R.maximalCompact) : G) * g * k := by
      rw [Subgroup.coe_inv, mul_assoc]
      exact eq_inv_mul_of_mul_eq (P.compactPart_mul_inducingPart (g * k))
    change (P.inducingPart (g * k) : G) ∈ W
    rw [e]
    exact Set.mul_mem_mul (Set.mul_mem_mul (P.compactPart (g * k))⁻¹.2 hg) k.2
  have hφ : Continuous fun s : P.inducingSubgroup =>
      Real.exp (-((η + P.rho) (P.splitCoord (P.inducingLevi s)))) :=
    Real.continuous_exp.comp ((η + P.rho).continuous_of_finiteDimensional.comp
      (P.continuous_splitCoord.comp P.continuous_inducingLevi)).neg
  obtain ⟨B₁, hB₁⟩ := hT.exists_bound_of_continuousOn hφ.continuousOn
  let ω : Set P.zeroLeviSubgroup :=
    (fun s : P.inducingSubgroup => (P.zeroLeviPart (P.inducingLevi s))⁻¹) '' T
  have hω : IsCompact ω :=
    hT.image (P.continuous_zeroLeviPart.comp P.continuous_inducingLevi).inv
  obtain ⟨B₂, hB₂⟩ := d.exists_iwasawaLogModulus_le_of_isCompact hω
  refine ⟨fun n => (max B₁ 0 * Real.exp B₂) *
      (Real.exp (-((η + P.rho) (P.splitCoord (P.inducingLevi (P.inducingPart (n : G)))))) *
        RealReductiveGroup.sphericalXi d
          (P.zeroLeviPart (P.inducingLevi (P.inducingPart (n : G))))),
    (hInt hR P d η hη μ hμ).const_mul _, ?_⟩
  intro g hg n
  have hs := hmem g hg (P.compactPart (n : G))
  have hf : 0 ≤ Real.exp (-((η + P.rho) (P.splitCoord (P.inducingLevi (P.inducingPart (n : G)))))) *
      RealReductiveGroup.sphericalXi d
        (P.zeroLeviPart (P.inducingLevi (P.inducingPart (n : G)))) :=
    (mul_pos (Real.exp_pos _) (RealReductiveGroup.sphericalXi_pos d _)).le
  have h1 := (Real.norm_eq_abs _ ▸ hB₁ _ hs : |_| ≤ B₁)
  have h2 := Real.exp_le_exp.mpr (hB₂ _ ⟨_, hs, rfl⟩)
  refine (P.xiMajorant_mul_le hM d η g n).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (((le_abs_self _).trans h1).trans (le_max_left _ _)) h2 (Real.exp_pos _).le
      (le_max_right _ _)) hf

end Langlands.RealReductive
