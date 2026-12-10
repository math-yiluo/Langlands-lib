import Langlands.Algebra.ParabolicCoinvariantAction
import Langlands.Representation.Archimedean.FormalAdjointCommutant
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientProof
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.InfinitesimalCharacterCenterFinite
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.Tempered
import Langlands.Representation.RealReductive.TemperedCoefficientExpansionReductionStatement
import Langlands.Representation.RealReductive.TemperedCoefficientLeadingExponents
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.ZeroReductiveProjection

/-! # Matrix coefficient hypotheses for coefficient asymptotics -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean MeasureTheory
open scoped BigOperators InnerProductSpace Manifold TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A coefficient of a centre-finite Harish-Chandra vector is a centre-finite smooth
function. The action on coefficients descends through the kernel of the coefficient map. -/
theorem isEnvelopingCenterFiniteFunction_coefficient
    (π : FrechetRepresentation.{v, w} G)
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π))
    (hdπ : ∀ (X : R.lieAlgebra) (x : harishChandraSpace R π),
      (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x : π.Space) = lieDerivativeFrechet R π X x)
    (ℓ : StrongDual ℂ π.Space) (x : harishChandraSpace R π)
    (hx : IsEnvelopingCenterFinite R dπ x) :
    IsEnvelopingCenterFiniteFunction R (fun g => ℓ (π.action g x)) := by
  let F : harishChandraSpace R π →ₗ[ℂ] G → ℂ :=
    LinearMap.pi fun g => (ℓ.comp (π.action g)).toLinearMap.comp (harishChandraSpace R π).subtype
  have hdiff (X : R.lieAlgebra) (y : harishChandraSpace R π) (g : G) :
      F (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) y) g = deriv (fun t : ℝ => F y (g * R.exp (t • X))) 0 := by
    have hd : HasLieDerivativeFrechet R π X (y : π.Space) (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) y : π.Space) := by
      rw [hdπ]
      have hsm : (y : π.Space) ∈ smoothVectorsFrechet R π := y.2.2
      rw [mem_smoothVectorsFrechet_iff] at hsm
      exact (hsm []).1 X
    simpa [F] using (RealReductiveGroup.hasDerivAt_coeff_mul_exp_smul ℓ g hd 0).deriv.symm
  have hstable (Z : R.complexLieAlgebra) : F.ker ≤ F.ker.comap (dπ Z) := by
    intro y hy
    change F (dπ Z y) = 0
    have hy₀ : F y = 0 := LinearMap.mem_ker.mp hy
    induction Z using TensorProduct.inductionOn with
    | tmul z X =>
      have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hreal : F (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) y) = 0 := by
        ext g
        rw [hdiff, hy₀]
        simp
      rw [hz, map_smul, LinearMap.smul_apply, map_smul, hreal, smul_zero]
    | add Z W hZ hW =>
      rw [map_add, LinearMap.add_apply, map_add, hZ, hW, add_zero]
  let quotient := Langlands.Algebra.UniversalEnveloping.quotientLieAction dπ F.ker hstable
  let e := F.quotKerEquivRange
  let d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F.range :=
    (e.conjAlgEquiv ℂ).toAlgHom.toLieHom.comp quotient
  have hF (Z : R.complexLieAlgebra) (y : harishChandraSpace R π) :
      F.rangeRestrict (dπ Z y) = d Z (F.rangeRestrict y) := by
    change e (F.ker.mkQ (dπ Z y)) = e (quotient Z (e.symm (e (F.ker.mkQ y))))
    rw [e.symm_apply_apply]
    rfl
  refine ⟨F.range, d, F.rangeRestrict x, rfl, ?_, ?_, ?_⟩
  · intro f
    obtain ⟨y, hy⟩ := f.property
    rw [← hy]
    exact contMDiff_orbitCoefficientFrechet y.2.2 ℓ []
  · intro X f g
    obtain ⟨y, hy⟩ := f.property
    have hf : F.rangeRestrict y = f := Subtype.ext hy
    rw [← hf, ← hF]
    exact hdiff X y g
  · unfold IsEnvelopingCenterFinite at hx ⊢
    have hspan :
        Set.range (fun z : R.envelopingCenter =>
          UniversalEnvelopingAlgebra.lift ℂ d z.val (F.rangeRestrict x)) =
        F.rangeRestrict '' Set.range (fun z : R.envelopingCenter =>
          UniversalEnvelopingAlgebra.lift ℂ dπ z.val x) := by
      rw [← Set.range_comp]
      congr 1
      funext z
      exact (envelopingAction_intertwine dπ d F.rangeRestrict hF z.val x).symm
    rw [hspan, Submodule.span_image]
    infer_instance

/-- Compact translates of a coefficient of two `K`-finite vectors span a finite-dimensional
space when the action is unitary on the zero group. -/
theorem isKBifiniteFunction_coefficient
    (π : HilbertRepresentation.{v, w} G) (hU : IsUnitaryOnZeroGroup R π)
    (x y : π.Space)
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact)
    (hy : y ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact) :
    IsKBifiniteFunction R (fun g => ⟪x, π.action g y⟫_ℂ) := by
  let ρ := (linearRepresentation π.action).comp R.maximalCompact.subtype
  let A := FiniteVectors.orbitSpan ρ x
  let B := FiniteVectors.orbitSpan ρ y
  let _ : FiniteDimensional ℂ A := hx
  let _ : FiniteDimensional ℂ B := hy
  let e := Module.finBasis ℂ A
  let F (i : Fin (Module.finrank ℂ A)) : B →ₗ[ℂ] G → ℂ :=
    LinearMap.pi fun g => (innerₛₗ ℂ (e i : π.Space)).comp
      ((π.action g).toLinearMap.comp B.subtype)
  let W : Submodule ℂ (G → ℂ) := ⨆ i, (F i).range
  have : FiniteDimensional ℂ W := by
    dsimp [W]
    infer_instance
  unfold IsKBifiniteFunction
  apply Submodule.finiteDimensional_of_le (S₂ := W)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨k₁, k₂⟩, rfl⟩
  let a : A := ⟨π.action ((k₁⁻¹ : R.maximalCompact) : G) x,
    FiniteVectors.action_mem_orbitSpan ρ k₁⁻¹ x⟩
  let b : B := ⟨π.action (k₂ : G) y, FiniteVectors.action_mem_orbitSpan ρ k₂ y⟩
  have ha : (a : π.Space) = ∑ i, e.repr a i • (e i : π.Space) := by
    change A.subtype a = ∑ i, e.repr a i • A.subtype (e i)
    simpa only [map_sum, map_smul] using congrArg A.subtype (e.sum_repr a).symm
  have hmove (z : π.Space) :
      ⟪x, π.action (k₁ : G) z⟫_ℂ = ⟪(a : π.Space), z⟫_ℂ := by
    let k : R.zeroGroup := ⟨k₁, R.maximalCompact_le_zeroGroup k₁.property⟩
    exact FormalAdjointCommutant.inner_map_right (π.action.comp R.zeroGroup.subtype) hU k x z
  have htranslate :
      (fun g : G => ⟪x, π.action ((k₁ : G) * g * (k₂ : G)) y⟫_ℂ) =
        ∑ i, star (e.repr a i) • F i b := by
    funext g
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hmove]
    rw [ha]
    simp only [Finset.sum_apply, Pi.smul_apply, sum_inner, inner_smul_left]
    rfl
  change (fun g : G => ⟪x, π.action ((k₁ : G) * g * (k₂ : G)) y⟫_ℂ) ∈ W
  rw [htranslate]
  exact W.sum_mem fun i _ =>
    W.smul_mem _ ((le_iSup (fun j => (F j).range) i) ⟨b, rfl⟩)

/-- The asymptotics statement gives finite leading exponents for each compact-finite
coefficient of a unitary tempered representation. Their real parts are nonpositive
on the closed chamber, and the expansions along standard faces come from regrouping
the same chamber expansion. -/
theorem exists_temperedCoefficientExpansion
    (hasAsymptotics : CoefficientAsymptoticsStatement.{u, v}) (hR : R.IsInnerType)
    (P₀ : ParabolicPair R) (hP₀ : P₀.IsMinimal)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (π : HilbertRepresentation.{v, w} G)
    (hirr : π.IsIrreducible) (hunit : π.IsUnitary) (htemp : IsTempered R π μ)
    (x y : π.Space)
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact)
    (hy : y ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact) :
    let f : G → ℂ := fun g => ⟪x, π.action g y⟫_ℂ
    ∃ E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact),
      E₀.IsChamberExpansion f ∧ E₀.HasFiniteLeadingExponents ∧ E₀.GrowthCriterion f ∧
      (∀ ν ∈ E₀.exponents, ∀ H ∈ P₀.closedPositiveChamber, (ν H).re ≤ 0) ∧
      ∀ (P : ParabolicPair R) (h : P₀.StandardFace P),
        ∃ E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact),
          E.IsFaceExpansion f ∧ E.HasFiniteLeadingExponents ∧ E.IsRegrouping h E₀ := by
  let f : G → ℂ := fun g => ⟪x, π.action g y⟫_ℂ
  change ∃ E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact),
    E₀.IsChamberExpansion f ∧ _
  have hadm : IsAdmissibleLC π.toFrechet.action R.maximalCompact :=
    R.isAdmissible_of_isIrreducible_isUnitary π hirr hunit
  have hchars := irreducibleAdmissibleCharacters 𝔸 G R π.toFrechet hirr hadm
  obtain ⟨ω, hω, hωπ⟩ := hchars.1
  let incl := Subgroup.inclusion (R.splitComponent_le_center hR)
  let χ := ω.comp incl
  have hχπ (a : R.splitComponent) (z : π.Space) : π.action (a : G) z = (χ a : ℂ) • z :=
    hωπ (incl a) z
  have hnorm (g : G) (z : π.Space) : ‖π.action g z‖ = ‖z‖ :=
    (LinearMap.norm_map_iff_inner_map_map (π.action g).toLinearMap).2 (hunit g) z
  have hχnorm (a : R.splitComponent) : ‖(χ a : ℂ)‖ = 1 := by
    let _ : Nontrivial π.Space := hirr.1
    obtain ⟨z, hz⟩ := exists_ne (0 : π.Space)
    have h := hnorm a z
    rw [hχπ a, norm_smul] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hz) (h.trans (one_mul _).symm)
  have hχf (a : R.splitComponent) (g : G) : f ((a : G) * g) = (χ a : ℂ) * f g := by
    change ⟪x, π.action ((a : G) * g) y⟫_ℂ = (χ a : ℂ) * ⟪x, π.action g y⟫_ℂ
    rw [map_mul, mul_apply_eq_comp, hχπ, inner_smul_right]
  obtain ⟨ρ, dπ, hHC⟩ := harishChandraModuleExists 𝔸 G R π.toFrechet
  let yHC : harishChandraSpace R π.toFrechet :=
    ⟨y, (harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm).symm ▸ hy⟩
  have hyZ := isEnvelopingCenterFinite_of_hasInfinitesimalCharacter R dπ
    ((hchars.2 ρ dπ hHC).1 hR) yHC
  let ℓ : StrongDual ℂ π.Space := innerSL ℂ x
  have hfZ : IsEnvelopingCenterFiniteFunction R f :=
    isEnvelopingCenterFiniteFunction_coefficient π.toFrechet dπ hHC.2.1 ℓ yHC hyZ
  obtain ⟨E₀, hchamber, hfinite, hgrowth, hLp, hfaces⟩ :=
    hasAsymptotics 𝔸 G R hR P₀ hP₀ f hfZ (isKBifiniteFunction_coefficient π htemp.1 x y hx hy)
  refine ⟨E₀, hchamber, hfinite, hgrowth, ?_, hfaces⟩
  intro ν hν H hH
  refine CoefficientExpansion.real_nonpos_of_memLp_gt_two μ hfinite hgrowth hLp
    ⟨χ, hω.comp (continuous_subtype_val.subtype_mk _), hχnorm, hχf⟩ ?_
    (fun p hp => htemp.2 p hp x hx y hy) hν hH
  refine ⟨1 + ‖x‖ * ‖y‖, by positivity, fun g => ?_⟩
  exact (norm_inner_le_norm x (π.action g y)).trans (by rw [hnorm]; linarith)

/-- The scalar asymptotics reduce tempered matrix coefficient expansions. -/
theorem temperedCoefficientExpansionReduction :
    TemperedCoefficientExpansionReductionStatement.{u, v, w} := by
  intro hAsymptotics 𝔸 _ _ _ _ _ G _ _ _ R hR P₀ hP₀ _ _ μ _ π hirr hunit htemp x hx y hy
  exact exists_temperedCoefficientExpansion hAsymptotics hR P₀ hP₀ μ π hirr hunit htemp x y hx hy

end Langlands.RealReductive
