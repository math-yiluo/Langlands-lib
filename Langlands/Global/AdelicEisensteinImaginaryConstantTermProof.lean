import Langlands.Global.AdelicEisensteinWeakBruhatReduction
import Langlands.Global.AdelicEisensteinContinuationInputs
import Langlands.Global.AdelicInducedHarishChandraProof
import Langlands.Global.AdelicContinuousCuspidalProjectionProof
import Langlands.Global.AdelicEisensteinHolomorphicGrowthLift
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicStandardTopAutomorphy
import Langlands.Global.AdelicConstantTermEvaluation
import Langlands.Global.AdelicConstantTermTransitivity
import Langlands.Global.AdelicEisensteinConstantTermDecayReduction
import Langlands.Global.AdelicCuspidalProjectionExistenceReduction
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Analysis.Meromorphic.CoordinateGluing
import Langlands.Analysis.SeveralComplex.MeromorphicDomainExtension

/-! # The constant term of a continued Eisenstein series on the imaginary axis

Proof of `Langlands.Global.EisensteinImaginaryConstantTermStatement`: for a pointwise
continuation `E` of the Eisenstein series `E(φ, λ)` of a square-integrable induced form, with
one domain of holomorphy `D_E` containing the imaginary axis, the constant term
`λ ↦ E(λ)_{P_J}(g)` is meromorphic in coordinates with the same domain `D_E`, and at every
imaginary parameter `E(λ)_{P_J}` is automorphic on `U_J(𝔸) M_J(F) \ G(𝔸)`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic

set_option maxHeartbeats 1600000 in
theorem eisensteinImaginaryConstantTerm : EisensteinImaginaryConstantTermStatement := by
  intro F _ _ G _ _ _ fam I J K hKI hKmax hKM N d rho hsmooth hrho φ hφ _ r _ _ _ hA hT E DE
    hDE hEmero hEreg
  classical
  let hcalc := adelicDifferentialCommutator_of_smooth F G hsmooth
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  have hφaut : IsAutomorphicFunctionOn F G hsmooth hcalc
      (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)) Kinf rho φ := hφ.1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- `N = 0`: `G(𝔸)` has one point and the constant term is the function itself.
    have hsub := subsingleton_adelicGroupPoints_of_rank_zero rho hrho
    refine ⟨DE, hDE, fun g => ?_, fun x => ?_⟩
    · have h : (fun lam => fam.constantTerm J (E lam) g) = fun lam => E lam g :=
        funext fun lam => ConstantTermDecay.constantTerm_eq_of_subsingleton fam J (E lam) g
      rw [h]
      exact hEmero g
    · refine isAutomorphicFunctionOn_of_subsingleton hsmooth _ _ Kinf rho
        (fun y _ g => congrArg _ (Subsingleton.elim _ _)) ?_
      refine ⟨‖fam.constantTerm J (E (imaginaryParameter F (fam.P I) x)) 1‖ + 1, by positivity,
        0, fun g => ?_⟩
      rw [Subsingleton.elim g 1, Real.rpow_zero, mul_one]
      linarith
  have hMero : EisensteinMeromorphicContinuationStatement.{0} :=
    eisensteinMeromorphicContinuation_of_induced_of_continuousCuspidalProjection
      inducedHarishChandraEquations continuousCuspidalProjectionExistence
  have hG := fam.connectedReductive
  have hUR := fam.isUnipotentRadical I
  refine ⟨DE, hDE, fun g => ?_, fun x => ?_⟩
  · -- Meromorphy in one chart `e₀`, then in every chart.
    let := finiteDimensional_complexCharacterParameter r hG
    let X := ComplexCharacterParameter F (fam.P I)
    let m := Module.finrank ℂ X
    let e₀ : (Fin m → ℂ) ≃ₗ[ℂ] X := (Module.finBasis ℂ X).equivFun.symm
    let j := fam.iU J ≫ fam.p J
    let := fam.compactSpace_radicalRationalQuotient J
    let φs : AdelicGroupPoints F G → (Fin m → ℂ) → ℂ :=
      fun y s => fam.constantTerm J (E (e₀ s)) y
    have hloc : ∀ s₀, HasLocalMeromorphicData φs s₀ := by
      intro s₀
      obtain ⟨W, hsW, R, L, _, f, Df, hf, hfD⟩ :=
        exists_local_frechet_open_of_eisensteinContinuation r hA hT hKI hMero hG hUR rho hN hrho
          hsmooth hcalc hKmax hφaut hEmero hEreg e₀ s₀
      refine hasLocalMeromorphicData_of_isMeromorphicOn hf
        (fun y => subgroupConstantTermEvalCLM F G rho hN hrho hsmooth hcalc R L j y)
        (fun t ht y => ?_) hsW
      rw [subgroupConstantTermEvalCLM_apply, hfD t ht]
      rfl
    obtain ⟨U₀, hU₀⟩ := exists_isMeromorphicOn_of_local hloc
    have hDEo : IsOpen (e₀ ⁻¹' DE) := ((hEmero 1).2 m e₀).1
    have hDEd : Dense (e₀ ⁻¹' DE) := ((hEmero 1).2 m e₀).2.1
    have hdiff : DifferentiableOn ℂ (φs g) (e₀ ⁻¹' DE) := by
      intro s₀ hs₀
      obtain ⟨V, R, L, hVo, hsV, _, _, v, hv, hvE⟩ :=
        eisensteinWeaklyHolomorphicGrowthLift (fam.iU I) r hA hT hKI rho hsmooth hcalc hMero hG
          hUR hKmax hN hrho φ hφaut E DE hEmero hEreg e₀ s₀ hs₀
      have hV : DifferentiableOn ℂ (φs g) V := by
        refine (hv (subgroupConstantTermEvalCLM F G rho hN hrho hsmooth hcalc R L j g)).congr
          (fun s hs => ?_)
        rw [subgroupConstantTermEvalCLM_apply, hvE s hs]
        rfl
      exact ((hV s₀ hsV).differentiableAt (hVo.mem_nhds hsV)).differentiableWithinAt
    have hU₀o : IsOpen U₀ := (hU₀ g).1
    have hU₀d : Dense U₀ := (hU₀ g).2.1
    have hmer : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) (φs g) (U₀ ∩ e₀ ⁻¹' DE) :=
      (hU₀ g).congr_mono (hU₀o.inter hDEo) (hU₀d.inter_of_isOpen_left hDEd hU₀o)
        inter_subset_left (fun _ _ => rfl)
    exact isMeromorphicInCoordinatesOn_of_coordinates e₀
      (hmer.of_extension inter_subset_right hDEo hdiff (fun _ _ => rfl))
  · -- Automorphy at an imaginary parameter.
    have hEaut := eisensteinHolomorphyAutomorphy (fam.iU I) r hA hT hKI rho hsmooth hcalc hMero
      hG hUR hKmax hN hrho φ hφaut E DE hEmero hEreg _ (hDE ⟨x, rfl⟩)
    have htop : fam.IsAutomorphicOn hsmooth Kinf rho fam.top
        (E (imaginaryParameter F (fam.P I) x)) :=
      (fam.isAutomorphicOn_top_iff rho hsmooth hcalc Kinf _).mpr hEaut
    exact constantTermAutomorphy F G fam Kinf rho hsmooth hrho fam.top J (fam.le_top J) _ htop

end Langlands.Global
