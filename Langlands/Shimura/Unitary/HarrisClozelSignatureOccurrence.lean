import Langlands.Shimura.Unitary.HarrisClozelSignatureEvaluation
import Langlands.Shimura.Unitary.HarrisClozelRealBaseFactorization
import Langlands.Shimura.Unitary.HarrisClozelRealBaseInfinity

/-! # Complex signature factors of the infinite representation over the real subfield -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open scoped CategoryTheory.MonObj NumberField
open NumberField Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.Algebra Langlands.Archimedean Langlands.Automorphic
open Langlands.Shimura.ClozelRealPlace Langlands.Global.CMConjugation
open Langlands.Automorphic.OperatorDeterminantSlice
open scoped Classical

namespace Langlands.Shimura.HarrisClozel
attribute [local instance 100] LieRing.ofAssociativeRing
variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]
  [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)
local notation "regroup" => divisionRealBaseAdelicEquiv (E := E) (F := F) (A := A)
local notation "L2d" => Lp ℂ 2 (canonicalMeasure F Gd)
local notation "Inf" => InfiniteAdelicGroupPoints E Ge

local notation "regroupInf" => divisionRealBaseInfiniteEquiv (E := E) (F := F) (A := A)
variable {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)
  (hΦ : IsCMSection E F Φ)

/-- Signature coordinates on the regrouped infinite group over the real field. -/
def realBaseSignatureProduct : Inf ≃ₜ* ((E →+* ℝ) → ComplexGroup (r + 1)) :=
  (regroupInf).symm.trans (signatureInfiniteProduct D C hΦ)

/-- The corresponding inclusion of a single complex factor over the real field. -/
def realBaseSignatureInclusion (τ : E →+* ℝ) : ComplexGroup (r + 1) →* Inf :=
  (regroupInf).toMonoidHom.comp (signatureInclusion D C hΦ τ)

variable {hCST : CentralSplitTorusCharacterStatement.{0}}
  {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
  (T : Subrepresentation (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG))
  (hd : D.IsDivision) (hT : IsUniqueClosedCopy T) (hs : IsInvolutionStable D T.toRepresentation)
  (L : ∀ v, RealBaseFactor (divisionRealBaseSummand T D hd hT hs) v)
  (U : ∀ w : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F
    (divisionGroup (E := F) (A := A)) (.inr w)))
  (μp : ∀ v : Global.FinitePlace E, Measure (PlaceGroupPoints E
    (divisionGroup (E := E) (A := A)) (.inr v)))
  [∀ v, (μp v).IsHaarMeasure]
  (μinf : Measure (InfiniteAdelicGroupPoints E (divisionGroup (E := E) (A := A))))

variable {D T hd hT hs L U μp μinf}
  (W : RealBaseFactorization D T hd hT hs L U μp μinf)

namespace RealBaseFactorization

local notation "R" => divisionRealBaseSummand T D hd hT hs

private theorem bounded_infinite :
    HasBoundedOccurrence (R).π (ofInfinite E Ge).toMonoidHom W.σ := by
  let _ := W.irreducible.1
  obtain ⟨j, hj, hi⟩ := W.occurrence
  let i : W.H →ₗᵢ[ℂ] T.toSubmodule :=
    ⟨j.toLinearMap.codRestrict T.toSubmodule hj, j.norm_map⟩
  exact HasBoundedOccurrence.of_isometry i (fun g x => Subtype.ext (hi g x))

theorem occurs_infinite {M V : Type} [Group M] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (κ : M →* InfiniteAdelicGroupPoints F Gd) (ρ : M →* (V →L[ℂ] V))
    (J : V →L[ℂ] T.toSubmodule) (hn : J ≠ 0)
    (hj : ∀ g x, J (ρ g x) = T.toRepresentation (ofInfinite F Gd (κ g)) (J x)) :
    HasBoundedOccurrence W.σ ((regroupInf).toMonoidHom.comp κ) ρ := by
  have : CompleteSpace T.toSubmodule := hT.1.2.1.completeSpace_coe
  refine W.bounded_infinite.inside ⟨⟨J, fun g x => ?_⟩, hn⟩ ?_
    (R).irreducible (R).inner_map (fun a =>
      (show W.H →ₗᵢ[ℂ] W.H from ⟨(W.σ a).toLinearMap, W.norm a⟩).inner_map_map)
  · change J (ρ g x) = (R).π (ofInfinite E Ge (regroupInf (κ g))) (J x)
    rw [hj, ← divisionRealBaseAdelicEquiv_ofInfinite]
    apply Subtype.ext
    change _ = (canonicalL2RightAction F Gd hCST hG) ((regroup).symm (regroup
      (ofInfinite F Gd (κ g)))) (J x).val
    rw [ContinuousMulEquiv.symm_apply_apply]
    rfl
  · intro a
    refine ⟨infinite E Ge a, ofFinite E Ge (finite E Ge a), ?_,
      fun y => (factors_commute E Ge y (finite E Ge a)).eq⟩
    change a = ofInfinite E Ge _ * ofFinite E Ge _
    rw [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul, pair_projections]

variable [IsCMField F] [CompactSpace (AdeleQuotient F)]
attribute [local instance] placeEnvelopingRationalAddCommGroup placeEnvelopingContinuousAddCommGroup
  placeEnvelopingSmoothAddCommGroup placeEnvelopingFormsAddCommGroup placeEnvelopingStableAddCommGroup
  OperatorRealization.placeEnvelopingSpaceAddCommGroup

/-- At each embedding a factor of the prescribed infinitesimal character occurs
in the regrouped infinite summand. -/
theorem exists_signatureFactor (S : CuspidalOperatorRealization F r)
    (hs : S.isoClass.IsConjugateSelfDual)
    {wt : EmbeddingIndex F → Fin (r + 1) → ℤ} {ψ : EnvelopingCenter F (r + 1) →ₐ[ℂ] ℂ}
    (ha : ∀ j, StrictAnti (wt j))
    (hψ : IsHighestWeightCharacter F (r + 1) (fun j i => (wt j i : ℂ)) ψ)
    (hS : S.realization.HasInfinitesimalCharacter ψ)
    (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
    (hb : ComputesBandInnerProduct S.realization b)
    (h : IsInfiniteTransfer (A := A) (adelicCompletion S χ hχ hSχ b hb).action T.toRepresentation)
    (τ : E →+* ℝ) :
    ∃ P : ComplexGroupRepresentation (r + 1),
      HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight (clozelCoefficientWeight Φ wt τ)) ∧
      HasBoundedOccurrence W.σ (realBaseSignatureInclusion D C hΦ τ) P.action := by
  obtain ⟨s, hfac⟩ := h.exists_complexFactors S hs ha hψ hS χ hχ hSχ b hb
  obtain ⟨P, hp, J, hn, hj⟩ := hfac (complexPlaceOf (Φ τ)) (complexOrientationOf (Φ τ))
  rw [complexCoefficientAt_embedding] at hp
  refine ⟨P, hp, ?_⟩
  obtain ⟨u, hu⟩ := divisionInfiniteInclusion_signature D C hΦ s τ
  let κ := (signatureInclusion D C hΦ τ).comp (MulAut.conj u).toMonoidHom
  have ho := W.occurs_infinite κ P.action J hn (by
    intro g x
    rw [hj, hu]
    rfl)
  let inc := realBaseSignatureInclusion D C hΦ τ
  refine ho.conjugate inc (inc u⁻¹) (fun g => ?_)
  change inc u⁻¹ * inc (u * g * u⁻¹) = inc g * inc u⁻¹
  rw [← map_mul, ← map_mul, ← mul_assoc, inv_mul_cancel_left]

end RealBaseFactorization
end Langlands.Shimura.HarrisClozel
