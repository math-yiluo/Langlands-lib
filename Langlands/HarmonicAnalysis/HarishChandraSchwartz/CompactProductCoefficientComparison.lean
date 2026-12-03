import Langlands.Representation.Plancherel.CompactProductChartCoefficient

/-! # Coefficient tensor comparisons in the compact product chart -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV uG uI

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.Plancherel

section ComposedChartCoefficient

open Induction

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {P M U : Subgroup G} {I : Type uI} (ν : I → (M →* ℝ≥0ˣ))
  (h : IsSemidirectDecomposition P M U) (K : OpenSubgroup G)
  (hU : IsClosed (U : Set G)) (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  (hν : ∀ i, Continuous (ν i)) (hr : Continuous h.projection)
  [LocallyCompactSpace P]
  (hG : ∀ g : G, Measure.modularCharacter g = 1)
  (hδ : ∀ q : P, Measure.modularCharacter q =
    (HaarModulus.closedRestrictCharacter U hU P h.le_normalizer q : ℝ≥0))
  (A : SmoothRep.{0, uG, uV} ℂ M)

/-- `coefficientMap_compactProductChart` for the coefficient map composed with the inverse
compact picture, as a single linear map applied to the chart of `a ⊗ b`. -/
theorem coefficientMap_comp_compactProductChart (z w : unramifiedCharacters ν)
    (hA : (A.twist z.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)).IsAdmissible)
    (a : CompactInductionPicture h K A) (b : CompactInductionPicture h K A.contragredient)
    (x : G) :
    (CompactInduction.coefficientMap h hU
        (A.twist z.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)) K hK hP hr
        (compactFactorization_mem K hPK) hG hδ hA ∘ₗ
      (productInducedCompactEquiv ν h K hP hK hν hr hU hPK z A).symm.toLinearEquiv.toLinearMap)
        (normalizedCompactProductChart ν h K hU hP hK hPK hν hr A w (a ⊗ₜ[ℂ] b)) x =
      ∫ k : K, smoothDualPairing
          (A.twist z.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)).representation
        (Induction.eval P (inducingRepresentation h hU
            (A.twist z.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)).contragredient)
          ((normalizedDualCompactEquiv ν h K hU hP hK hPK hν hr A z).symm b) k)
        (Induction.eval P (inducingRepresentation h hU
            (A.twist z.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)))
          ((unramifiedNormalizedInductionCompactEquiv h K hU hP hK hPK ν hν hr z A).symm a)
          ((k : G) * x))
        ∂CompactInduction.measure K hK :=
  coefficientMap_compactProductChart ν h K hU hP hK hPK hν hr hG hδ A z w hA a b x

local notation "Bz(" z ")" => A.twist (z).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)
local notation "κc(" z ")" => unramifiedNormalizedInductionCompactEquiv h K hU hP hK hPK ν hν hr z A
local notation "κcᵛ(" z ")" => normalizedDualCompactEquiv ν h K hU hP hK hPK hν hr A z
local notation "κc₂(" z ")" => productInducedCompactEquiv ν h K hP hK hν hr hU hPK z A
local notation "chartc" => normalizedCompactProductChart ν h K hU hP hK hPK hν hr A
local notation "Ec(" z "," hA ")" => CompactInduction.integralDualEquiv h hU hP hr K hK
  (compactFactorization_mem K hPK) hG hδ (Bz(z)) hA

/-- The compact picture of the product-induced function whose coefficient tensor is `v ⊗ ℓ` is
the fixed compact product chart of the compact pictures of `v` and of the integral dual of `ℓ`.
The chart may be taken at any parameter `w`. -/
theorem productInducedCompactEquiv_coefficientTensorEquiv_symm_tmul
    (z w : unramifiedCharacters ν) (hA : (Bz(z)).IsAdmissible)
    (v : (normalizedInductionFunctor h hU).obj (Bz(z)))
    (ℓ : SmoothDual ((normalizedInductionFunctor h hU).obj (Bz(z))).representation) :
    κc₂(z) ((CompactInduction.coefficientTensorEquiv h hU (Bz(z)) K hK hP hr
        (compactFactorization_mem K hPK) hG hδ hA).symm (v ⊗ₜ[ℂ] ℓ)) =
      chartc w (κc(z) v ⊗ₜ[ℂ] κcᵛ(z) (Ec(z, hA) ℓ)) := by
  let : CompactSpace (Induction.LeftQuotient P) :=
    compactSpace_leftQuotient_of_compact_representatives P hK (compactFactorization_mem K hPK)
  have h₁ : (CompactInduction.coefficientTensorEquiv h hU (Bz(z)) K hK hP hr
      (compactFactorization_mem K hPK) hG hδ hA).symm (v ⊗ₜ[ℂ] ℓ) =
      normalizedProductInductionTensorEquiv h h hU hU (Bz(z)) (Bz(z)).contragredient
        (v ⊗ₜ[ℂ] Ec(z, hA) ℓ) := rfl
  have h₂ : chartc z (κc(z) v ⊗ₜ[ℂ] κcᵛ(z) (Ec(z, hA) ℓ)) =
      κc₂(z) (normalizedProductInductionTensorEquiv h h hU hU (Bz(z)) (Bz(z)).contragredient
        ((κc(z)).toLinearEquiv.symm (κc(z) v) ⊗ₜ[ℂ]
          (κcᵛ(z)).symm (κcᵛ(z) (Ec(z, hA) ℓ)))) := rfl
  have hv : (κc(z)).toLinearEquiv.symm (κc(z) v) = v := (κc(z)).toLinearEquiv.symm_apply_apply v
  have hℓ : (κcᵛ(z)).symm (κcᵛ(z) (Ec(z, hA) ℓ)) = Ec(z, hA) ℓ :=
    (κcᵛ(z)).symm_apply_apply _
  refine (congrArg (κc₂(z)) h₁).trans ?_
  refine (congrArg (fun t => κc₂(z) (normalizedProductInductionTensorEquiv h h hU hU (Bz(z))
    (Bz(z)).contragredient t)) (congrArg₂ (fun x y => x ⊗ₜ[ℂ] y) hv hℓ)).symm.trans ?_
  exact h₂.symm.trans
    (LinearEquiv.congr_fun (normalizedCompactProductChart_eq ν h K hU hP hK hPK hν hr A z w) _)

/-- Express the inverse chart comparison using the composite linear equivalence. -/
theorem compactCoefficientTensorEquiv_symm_tmul
    (z w : unramifiedCharacters ν) (hA : (Bz(z)).IsAdmissible)
    (v : (normalizedInductionFunctor h hU).obj (Bz(z)))
    (ℓ : SmoothDual ((normalizedInductionFunctor h hU).obj (Bz(z))).representation) :
    ((κc₂(z)).toLinearEquiv.symm.trans
      (CompactInduction.coefficientTensorEquiv h hU (Bz(z)) K hK hP hr
        (compactFactorization_mem K hPK) hG hδ hA).toLinearEquiv).symm (v ⊗ₜ[ℂ] ℓ) =
      chartc w (κc(z) v ⊗ₜ[ℂ] κcᵛ(z) (Ec(z, hA) ℓ)) := by
  rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
  exact productInducedCompactEquiv_coefficientTensorEquiv_symm_tmul ν h K hU hP hK hPK hν hr
    hG hδ A z w hA v ℓ

end ComposedChartCoefficient

end Langlands.Plancherel
