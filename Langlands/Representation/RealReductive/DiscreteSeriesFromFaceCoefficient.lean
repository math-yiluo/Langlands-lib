import Langlands.Representation.RealReductive.CentralRegularAdmissibility
import Langlands.Representation.RealReductive.CentralRegularHarishChandraMap
import Langlands.Representation.RealReductive.DiscreteSeriesFromRegularEvaluation
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Langlands.Representation.RealReductive.ParabolicCoefficientCentralEquations
import Langlands.Representation.RealReductive.ParabolicCoefficientCenterFinite
import Langlands.Representation.RealReductive.ZeroLeviExpansionSquareIntegrability

/-! # From covariant face coefficients to discrete-series induction -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Archimedean
open scoped BigOperators TensorProduct

universe u v w

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "M" => P.zeroLevi
local notation "K" => P.zeroLevi.maximalCompact
local notation "S" => P.zeroLevi.smoothScalarFunctions
local notation "HC" => harishChandraSpace

local instance faceCoefficientNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance faceCoefficientNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance faceCoefficientExpCharts : ChartedSpace (M).lieAlgebra P.zeroLeviSubgroup :=
  (M).expChartedSpace

private theorem finiteDimensional_compactOrbit (π : HilbertRepresentation.{v, w} G)
    (y : HC R π.toFrechet) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : K => harishChandraKAction R π.toFrechet (P.zeroLeviCompactMap k) y)) := by
  let V := Submodule.span ℂ
    (Set.range fun k : R.maximalCompact => π.action (k : G) y.val)
  let : FiniteDimensional ℂ V := HarishChandraSpace.kFinite y.property
  let W := Submodule.span ℂ
    (Set.range fun k : K => harishChandraKAction R π.toFrechet (P.zeroLeviCompactMap k) y)
  let T : W →ₗ[ℂ] π.Space := (HC R π.toFrechet).subtype.comp W.subtype
  have hW : W ≤ V.comap (HC R π.toFrechet).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨P.zeroLeviCompactMap k, rfl⟩
  let U := T.codRestrict V (fun y => hW y.property)
  exact FiniteDimensional.of_injective (V₂ := ↥V) U (fun _ _ h =>
    W.injective_subtype ((HC R π.toFrechet).injective_subtype
      (congrArg (fun z : V => z.val) h)))

/-- A nonzero continuous face coefficient family with parabolic derivative
covariance, fixed left compact relations and strictly tempered transverse
expansions gives a discrete-series induction embedding. -/
def DiscreteSeriesFromFaceCoefficientStatement : Prop :=
  CoefficientAsymptoticsStatement.{u, v} →
  R.IsInnerType → (M).IsInnerType →
  (∀ [MeasurableSpace (M).zeroGroup] [BorelSpace (M).zeroGroup],
    DiscreteSeriesExistenceStatement.{u, v, w} M) →
  ∀ [R1Space P.zeroLeviSubgroup] [SecondCountableTopology P.zeroLeviSubgroup]
    [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
    (μ : Measure P.zeroLeviSubgroup) [μ.IsHaarMeasure] [SigmaFinite μ]
    [μ.IsMulRightInvariant] [μ.IsInvInvariant] [μ.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure μ],
    ∀ (π : HilbertRepresentation.{v, w} G), π.IsIrreducible → π.IsUnitary →
      ∀ (Q : ParabolicPair M), Q.IsMinimal →
        ∀ (ν : P.ComplexDual), (∀ X : P.splitPart, (ν X).re = 0) →
          ∀ (χ : R.envelopingCenter →ₐ[ℂ] ℂ),
            HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) χ →
            ∀ F : HC R π.toFrechet →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ), F ≠ 0 →
              (∀ y, Continuous (F y)) →
              (∀ k : K, ∀ y m,
                F (harishChandraKAction R π.toFrechet (P.zeroLeviCompactMap k) y) m =
                  F y (m * (k : P.zeroLeviSubgroup))) →
              (∀ X : (M).lieAlgebra, ∀ y m,
                HasDerivAt (fun t : ℝ => F y (m * (M).exp (t • X)))
                  (F (harishChandraLieAction R π.toFrechet
                    ((1 : ℂ) ⊗ₜ[ℝ] P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra X) y)
                    m) 0) →
              (∀ X : P.splitPart, ∀ y,
                F (harishChandraLieAction R π.toFrechet ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap X) y) =
                  (ν X + (P.rho X : ℂ)) • F y) →
              (∀ X : R.lieAlgebra, (X : 𝔸) ∈ P.nilradical →
                ∀ y, F (harishChandraLieAction R π.toFrechet ((1 : ℂ) ⊗ₜ[ℝ] X) y) = 0) →
              (∃ (n : ℕ) (k : Fin n → K) (c : K → Fin n → ℂ),
                ∀ (l : K) y m, F y ((l : P.zeroLeviSubgroup) * m) =
                  ∑ i, c l i * F y ((k i : P.zeroLeviSubgroup) * m)) →
              (∀ y, IsKBifiniteFunction M (F y) ∧
                ∃ (E : CoefficientExpansion Q (K × K)) (lam : Module.Dual ℝ Q.splitPart),
                  E.IsChamberExpansion (F y) ∧
                  (∀ H ∈ Q.closedPositiveChamber, H ≠ 0 → lam H < 0) ∧
                  ∀ a ∈ E.exponents, ∀ H ∈ Q.openPositiveChamber, (a H).re ≤ lam H) →
              ∃ δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup,
                P.IsCuspidal ∧ (M).IsIrreducibleDiscreteSeries δ ∧ δ.IsUnitary ∧
                ∃ e : π.Space →ₗᵢ[ℂ] (P.normalizedInduction δ ν).Space, ∀ g y,
                  e (π.action g y) = (P.normalizedInduction δ ν).action g (e y)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
theorem discreteSeriesFromFaceCoefficient : DiscreteSeriesFromFaceCoefficientStatement.{u, v, w} P := by
  intro hAsym hR hM hExist _ _ _ _ μ _ _ _ _ _ _ π hi hu Q hQ ν hν χ hχ
    F hF hcont hK hD hA hN ⟨n, k, c, hL⟩ hExp
  let d := harishChandraLieAction R π.toFrechet
  let step (X : (M).lieAlgebra) (y : HC R π.toFrechet) :=
    d ((1 : ℂ) ⊗ₜ[ℝ] P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra X) y
  have hSmooth (y : HC R π.toFrechet) : F y ∈ S :=
    (M).contMDiff_of_hasDerivAt_exp (fun y => F y) step hcont (fun y X m => hD X y m) y
  let L : HC R π.toFrechet →ₗ[ℂ] S := F.codRestrict S hSmooth
  obtain ⟨A, hAfin, hAeq⟩ := P.parabolicCoefficientCentralEquations
    Langlands.RealReductive.zeroLeviLieAlgebra ν d χ hχ L hD
    (fun X hX y => Subtype.ext (hN X hX y)) (fun X y => Subtype.ext (hA X y))
  have hcenter := P.parabolicCoefficientCenterFinite
    Langlands.RealReductive.zeroLeviLieAlgebra ν d χ hχ F hSmooth hD hN hA
  let B := (M).centralRegularSmoothSpace μ A k c
  have hB (y : HC R π.toFrechet) : L y ∈ B := by
    obtain ⟨hbi, E, lam, hE, hneg, hbound⟩ := hExp y
    refine ((M).mem_centralRegularSmoothSpace μ A k c (L y)).mpr ⟨?_, ?_, ?_⟩
    · exact CoefficientExpansion.zeroLeviExpansionSquareIntegrability (P := P) hAsym hM Q hQ (F y) (hcenter y)
        hbi E hE lam hneg hbound μ inferInstance
    · exact fun z hz => hAeq z hz y
    · intro l
      apply Subtype.ext
      funext m
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul, (M).smoothScalarBiTranslate_apply, mul_one]
      exact hL l y m
  let E := L.codRestrict B hB
  have hEne : E ≠ 0 := by
    intro h
    apply hF
    ext y : 1
    exact congrArg (fun A : HC R π.toFrechet →ₗ[ℂ] B => ((A y : S) : P.zeroLeviSubgroup → ℂ)) h
  let σ := (M).centralRegularRepresentation μ A k c hM
  have hadm : IsAdmissibleLC σ.action K := (M).centralRegularAdmissibility μ Q A k c hQ hAfin hM
  let i : σ.Space →ₗᵢ[ℂ] Lp ℂ 2 μ := ((M).centralRegularSubspace μ A k c).subtypeₗᵢ
  obtain ⟨U, hU, hULp, hUK, hUD⟩ :=
    (M).centralRegularHarishChandraMap μ A k c hM hadm
      ((harishChandraKAction R π.toFrechet).comp P.zeroLeviCompactMap) step E hEne
      (finiteDimensional_compactOrbit P π)
      (fun a y => Subtype.ext (funext fun m => by
        rw [(M).smoothScalarBiTranslate_apply, one_mul]
        exact hK a y m)) hD
  obtain ⟨hσ, J, hJ, _⟩ := (M).centralRegularSubspace_isUnitary μ A k c hM
  let T : HC M σ.toFrechet →ₗ[ℂ] Lp ℂ 2 μ := i.toLinearMap.comp (HC M σ.toFrechet).subtype
  have hT : Function.Injective T := i.injective.comp (HC M σ.toFrechet).injective_subtype
  have hTU (y) : T (U y) = (M).centralRegularSmoothToLp μ A k c (E y) := hULp y
  exact P.discreteSeriesFromRegularEvaluation hR hM hExist μ π σ ν hi hu hσ hadm hν J hJ U hU hUK
    (fun X y => by
      simp only [harishChandraLieAction_tmul, one_smul]
      simpa only [step, d, harishChandraLieAction_tmul, one_smul] using hUD X y)
    (fun X y => by
      change U (d ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap X) y) = _
      have h := hA X y
      have hEq : E (d ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap X) y) = (ν X + (P.rho X : ℂ)) • E y :=
        Subtype.ext (Subtype.ext h)
      apply hT
      change T (U (d ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap X) y)) = T ((ν X + (P.rho X : ℂ)) • U y)
      rw [map_smul, hTU, hTU, hEq, map_smul])
    (fun X hX y => by
      have hEq : E (d ((1 : ℂ) ⊗ₜ[ℝ] X) y) = 0 := Subtype.ext (Subtype.ext (hN X hX y))
      apply hT
      change T (U (d ((1 : ℂ) ⊗ₜ[ℝ] X) y)) = T 0
      rw [hTU, hEq, map_zero, map_zero])

end Langlands.RealReductive.ParabolicPair
