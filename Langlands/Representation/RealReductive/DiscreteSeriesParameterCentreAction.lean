import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.CompactCartanCharacterNonvanishingProof
import Langlands.Representation.RealReductive.CompactCartanRootNegationProof
import Langlands.Representation.RealReductive.CompactCartanWeylCharacterCentreProof
import Langlands.Representation.RealReductive.DiscreteSeriesParameterCentreActionStatement
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.NormOneRegularCharacterProof
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreProof

/-! # The centre action of a discrete series with a regular parameter -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open private center_mul_isRegular from
  Langlands.Representation.RealReductive.NormOneRegularCharacterProof
open private complexAdjoint_eq_self_of_mem_center from
  Langlands.Representation.RealReductive.CompactCartanWeylCharacterCentreProof

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- In the norm-one setting the central action is the restriction of the
identity Weyl character in the compact Cartan formula. -/
theorem discreteSeriesParameterCentreAction :
    DiscreteSeriesParameterCentreActionStatement.{u, v, w} R := by
  intro hzero hR hExp 𝔱 hZ μ π lam hπ
  obtain ⟨h𝔱, _, hReg, hμ, hirr, hdisc, η, Θ, hΘ, hF⟩ := hπ
  obtain ⟨ξ, d, ζ, hcont, hData, hRoot, hFormula⟩ := hF
  let B := R.compactCartanSubgroup 𝔱
  let W := R.compactWeylGroup 𝔱
  let N := weylNormalizer (Subgroup.connectedComponentOfOne G) B
  have hnorm := (compactCartanCharacterData R 𝔱 h𝔱).2.1
  have hpres (n : N) : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule :=
    hnorm n n.property
  have hpres' (n : N) : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱 :=
    hnorm _ (n⁻¹ : N).property
  have hone : R.weylAct 𝔱 ((1 : N) : G) (hpres' 1) lam = lam := by
    ext X
    rw [R.weylAct_apply]
    congr 1
    exact Subtype.ext (by simp)
  let ξ₀ := ξ (QuotientGroup.mk (1 : N))
  have hξ₀ : R.IsCharacterDifferential 𝔱 ξ₀
      (lam - RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam)) := by
    simpa only [hone] using (hData (1 : N) (hpres 1) (hpres' 1)).1
  refine ⟨ξ₀, hcont _, hξ₀, fun z x => ?_⟩
  have hUnit : π.IsUnitary := fun a => hdisc.1 ⟨a, hzero.symm ▸ Subgroup.mem_top a⟩
  have hAdm := R.isAdmissible_of_isIrreducible_isUnitary π hirr hUnit
  obtain ⟨χ, _, hχ⟩ := (irreducibleAdmissibleCharacters A G R π.toFrechet hirr hAdm).1
  let c : ℂ := χ z
  have hAct (y : π.Space) : π.action (z : G) y = c • y := hχ z y
  let zB : B := ⟨(z : G), hZ z.property⟩
  let z₀ : R.zeroGroup := ⟨z, hzero.symm ▸ Subgroup.mem_top (z : G)⟩
  obtain ⟨g, hg, hRegG, hnum⟩ := exists_nonzero_compactCartanNumerator R hExp h𝔱 hReg ξ d hData
  let b : B := ⟨(g : G), hg⟩
  let P := R.positiveRootsOfForm 𝔱 lam
  let Δ (b : B) : ℂ := ∏ᶠ α ∈ P, (1 - ((ζ α b : ℂˣ) : ℂ))
  let F (b : B) : ℂ := ∑ᶠ w : W, d w * ((ξ w b : ℂˣ) : ℂ)
  let q := (-1 : ℂ) ^ ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2)
  have hζ (α : 𝔱 →ₗ[ℝ] ℂ) (hα : α ∈ P) : ζ α zB = 1 := by
    have hneg := (compactCartanRootNegation R 𝔱 h𝔱 α hα.1).2
    obtain ⟨Y, hY, hY₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneg.2
    have he := hRoot α hα zB Y hY
    rw [complexAdjoint_eq_self_of_mem_center z.property] at he
    exact Units.ext (smul_left_injective ℂ hY₀ (he.symm.trans (one_smul ℂ Y).symm))
  have hΔ : Δ (zB * b) = Δ b := by
    apply finprod_mem_congr rfl
    intro α hα
    rw [map_mul, hζ α hα, one_mul]
  have hW (w : W) : ξ w zB = ξ₀ zB := by
    let n : N := Quotient.out w
    have hn : QuotientGroup.mk n = w := QuotientGroup.out_eq' w
    rw [← hn]
    exact compactCartanWeylCharacterCentre R hExp 𝔱 h𝔱 lam hReg n (hpres' n)
      ξ₀ (ξ (QuotientGroup.mk n)) hξ₀ (hData n (hpres n) (hpres' n)).1 zB z.property
  have hF : F (zB * b) = (ξ₀ zB : ℂ) * F b := by
    unfold F
    rw [mul_finsum]
    congr 1
    funext w
    rw [map_mul, hW w, Units.val_mul, mul_left_comm]
  have hgZ : ((z₀ * g : R.zeroGroup) : G) ∈ B := B.mul_mem zB.property hg
  have hRegZ : R.IsRegular ((z₀ * g : R.zeroGroup) : G) :=
    (center_mul_isRegular z (g : G)).mpr hRegG
  have hcov : Θ (z₀ * g) = c * Θ g :=
    (normOneRegularCharacter hzero hR μ hμ π η).2 Θ hΘ z c hAct g hRegG
  have he : Θ g * Δ b = q * F b := hFormula g hg hRegG
  have heZ : Θ (z₀ * g) * Δ (zB * b) = q * F (zB * b) := hFormula (z₀ * g) hgZ hRegZ
  rw [hcov, hΔ, hF, mul_assoc, he] at heZ
  have heq : c = (ξ₀ zB : ℂ) := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hnum)
    exact heZ.trans (mul_left_comm _ _ _)
  rw [hAct x, heq]

end Langlands.RealReductive
