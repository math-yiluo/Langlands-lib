import Langlands.Representation.Plancherel.NormalizedProductCompactTensor
import Langlands.Representation.Plancherel.CompactProductInducedCoefficients

/-! # Coefficients of a tensor in the fixed compact product chart -/

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option quotPrecheck false

universe uG uV uI

open MeasureTheory
open scoped TensorProduct NNReal

namespace Langlands.Plancherel

open Aubert.General Induction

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

local notation "B(" z ")" => A.twist (z).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)
local notation "C₁" => CompactInductionPicture h K A
local notation "C₂" => CompactInductionPicture h K A.contragredient
local notation "κ(" z ")" => unramifiedNormalizedInductionCompactEquiv h K hU hP hK hPK ν hν hr z
local notation "κᵛ(" z ")" => normalizedDualCompactEquiv ν h K hU hP hK hPK hν hr A z
local notation "κ₂(" z ")" => productInducedCompactEquiv ν h K hP hK hν hr hU hPK z A
local notation "chart" => normalizedCompactProductChart ν h K hU hP hK hPK hν hr A

include hPK in
omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace P] in
/-- The membership form of the compact factorization. -/
theorem compactFactorization_mem (g : G) : ∃ q ∈ P, ∃ k ∈ K, g = q * k := by
  obtain ⟨p, k, hg⟩ := hPK g
  exact ⟨p, p.property, k, k.property, hg⟩

/-- The coefficient of the product-induced function at the parameter `z` whose fixed compact
picture is the chart of `a ⊗ b` is the compact integral of the pairing of the extensions of `a`
and `b` at `z`. The chart may be taken at any parameter `w`. -/
def CompactProductChartCoefficientStatement : Prop :=
  ∀ (z w : unramifiedCharacters ν) (hA : (B(z)).IsAdmissible) (a : C₁) (b : C₂) (x : G),
    CompactInduction.coefficientMap h hU (B(z)) K hK hP hr
        (compactFactorization_mem K hPK) hG hδ hA
        ((κ₂(z)).symm (chart w (a ⊗ₜ[ℂ] b))) x =
      ∫ k : K, smoothDualPairing (B(z)).representation
        (Induction.eval P (inducingRepresentation h hU (B(z)).contragredient)
          ((κᵛ(z)).symm b) k)
        (Induction.eval P (inducingRepresentation h hU (B(z)))
          ((κ(z) A).symm a) ((k : G) * x))
        ∂CompactInduction.measure K hK

/-- Proof of `CompactProductChartCoefficientStatement`: the chart is parameter independent,
it is definitionally the product restriction of the tensor of the two extensions, and the
coefficient of a pure tensor is `CompactInduction.coefficientMap_tmul`. -/
theorem coefficientMap_compactProductChart :
    CompactProductChartCoefficientStatement ν h K hU hP hK hPK hν hr hG hδ A := by
  intro z w hA a b x
  let : CompactSpace (Induction.LeftQuotient P) :=
    compactSpace_leftQuotient_of_compact_representatives P hK (compactFactorization_mem K hPK)
  have hc : chart w (a ⊗ₜ[ℂ] b) =
      κ₂(z) (normalizedProductInductionTensorEquiv h h hU hU (B(z)) (B(z)).contragredient
        (((κ(z) A).symm a) ⊗ₜ[ℂ] ((κᵛ(z)).symm b))) :=
    (LinearEquiv.congr_fun (normalizedCompactProductChart_eq ν h K hU hP hK hPK hν hr A w z)
      (a ⊗ₜ[ℂ] b)).trans rfl
  have hs : (κ₂(z)).symm (chart w (a ⊗ₜ[ℂ] b)) =
      normalizedProductInductionTensorEquiv h h hU hU (B(z)) (B(z)).contragredient
        (((κ(z) A).symm a) ⊗ₜ[ℂ] ((κᵛ(z)).symm b)) :=
    (congrArg (κ₂(z)).symm hc).trans (Representation.Equiv.symm_apply_apply _ _)
  exact (congrArg (fun f => CompactInduction.coefficientMap h hU (B(z)) K hK hP hr
    (compactFactorization_mem K hPK) hG hδ hA f x) hs).trans
    (CompactInduction.coefficientMap_tmul h hU (B(z)) K hK hP hr
      (compactFactorization_mem K hPK) hG hδ hA _ _ x)

end Langlands.Plancherel
