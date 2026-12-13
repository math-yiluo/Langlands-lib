import Langlands.Representation.Archimedean.ReductiveQuadraticDistributionSplit
import Langlands.Algebra.NilpotentAdjointEulerElement
import Langlands.Analysis.BilinFormWallNull
import Langlands.HarmonicAnalysis.Distribution.QuadraticLevelRaising

/-! # The derived quadratic level of a reductive Lie algebra -/

noncomputable section

open LieAlgebra Module MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions
open Langlands.Algebra Langlands.Analysis Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [LieAlgebra.IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)]
  {A : Opens L}

local notation "Z" => LieAlgebra.center ℝ L
local notation "S" => derivedSeries ℝ L 1
local notation "inclS" => LieHom.toLinearMap (LieIdeal.incl S)
local notation "projS" => LieHom.toLinearMap (derivedPart (K := ℝ) (L := L))
local notation "P" => realLieDerivedEulerField (L := L)

/-- The quadratic level of the projection to the derived ideal. -/
def derivedQuadraticLevel (B : LinearMap.BilinForm ℝ L) : L → ℝ :=
  projectedQuadraticLevel B P

theorem realLieDerivedEulerField_idempotent (x : L) : P (P x) = P x :=
  congrArg inclS (derivedPart_coe (projS x))

theorem trace_realLieDerivedEulerField : LinearMap.trace ℝ L (P).toLinearMap = finrank ℝ S := by
  have h : LinearMap.comp projS inclS = 1 := LinearMap.ext fun x => derivedPart_coe x
  change LinearMap.trace ℝ L (LinearMap.comp inclS projS) = _
  rw [LinearMap.trace_comp_comm', h]
  exact LinearMap.trace_id ℝ S

variable (B : LinearMap.BilinForm ℝ L) (hs : B.IsSymm) (hi : B.lieInvariant L)

include hi in
theorem bilinForm_realLieDerivedEulerField (x y : L) : B x (P y) = B (P x) (P y) := by
  obtain ⟨⟨z, u⟩, rfl⟩ := (centerProdDerivedEquiv (K := ℝ) (L := L)).toLinearEquiv.surjective x
  have h : (S : LieSubalgebra ℝ L).toSubmodule ≤ (B (z : L)).ker := by
    rw [coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨v, w, rfl⟩
    change B (z : L) ⁅v, w⁆ = 0
    rw [← neg_eq_zero, ← hi, show ⁅v, (z : L)⁆ = 0 from z.2 v, map_zero, LinearMap.zero_apply]
  have he : P (centerProdDerivedEquiv (K := ℝ) (z, u)) = (u : L) :=
    congrArg inclS (derivedPart_centerProdDerivedEquiv z u)
  change B (centerProdDerivedEquiv (K := ℝ) (z, u)) (P y) = B (P (centerProdDerivedEquiv (K := ℝ) (z, u))) (P y)
  rw [he, centerProdDerivedEquiv_apply, map_add, LinearMap.add_apply,
    show B (z : L) (P y) = 0 from h (projS y).2, zero_add]

include hs hi in
theorem symm_realLieDerivedEulerField (x y : L) : B (P x) y = B (P y) x := by
  rw [hs.eq, bilinForm_realLieDerivedEulerField B hi, hs.eq (P y) x,
    bilinForm_realLieDerivedEulerField B hi x, hs.eq]

include hs hi in
theorem derivedQuadraticLevel_eq (x : L) : derivedQuadraticLevel B x = B (P x) (P x) := by
  change B (P x) x = _
  rw [hs.eq, bilinForm_realLieDerivedEulerField B hi]

include hs hi in
theorem commute_quadraticLevelRaising_adjoint (z : L) :
    Commute (quadraticLevelRaising (Ω := A) B P)
      (linearFieldDistributionAction (continuousRealLieAdjoint z)) := by
  apply commute_quadraticLevelRaising_field B P (symm_realLieDerivedEulerField B hs hi)
  intro x
  rw [continuousRealLieAdjoint_apply, hs.eq, bilinForm_realLieDerivedEulerField B hi]
  have hp : P ⁅z, x⁆ = ⁅z, P x⁆ := by
    change inclS (derivedPart ⁅z, x⁆) = LieAlgebra.ad ℝ L z (inclS (projS x))
    rw [LieHom.map_lie, ad_eq_comp_derivedPart (K := ℝ) z]
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieIdeal.incl_apply, derivedPart_coe]
    rfl
  rw [hp]
  have h := hi z (P x) (P x)
  rw [hs.eq (P x) ⁅z, P x⁆] at h
  linarith

include hs hi in
theorem derivedQuadraticLevel_eq_zero_of_nilpotent [LieAlgebra.IsKilling ℝ S]
    {x : L} (hx : IsNilpotent (LieAlgebra.ad ℝ L x)) : derivedQuadraticLevel B x = 0 := by
  obtain ⟨w, hw⟩ := exists_lie_eq_of_isNilpotent_ad (projS x)
    ((isNilpotent_ad_iff_derivedPart (K := ℝ) x).mp hx)
  have he : ⁅(w : L), P x⁆ = P x := congrArg inclS hw
  have h := hi (w : L) (P x) (P x)
  rw [he] at h
  rw [derivedQuadraticLevel_eq B hs hi]
  linarith

include hs hi in
theorem ae_derivedQuadraticLevel_ne_zero [Nontrivial S] [MeasurableSpace L] [BorelSpace L]
    (hB : B.Nondegenerate) (μ : Measure L) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, derivedQuadraticLevel B x ≠ 0 := by
  refine ae_bilinForm_self_ne_zero (LinearMap.comp B (P).toLinearMap) ?_ μ
  by_contra! h
  change ∀ x, B (P x) x = 0 at h
  obtain ⟨u, hu⟩ := exists_ne (0 : S)
  apply hu
  apply Subtype.ext
  change (u : L) = 0
  rw [← show P (u : L) = (u : L) from congrArg inclS (derivedPart_coe u)]
  apply hB.1
  intro y
  have hh := h ((u : L) + y)
  simp only [map_add, LinearMap.add_apply, h] at hh
  rw [symm_realLieDerivedEulerField B hs hi y] at hh
  linarith

end Langlands.Archimedean
