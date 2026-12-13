import Langlands.Representation.RealReductive.CoefficientAsymptoticsInputs
import Langlands.Representation.RealReductive.FaceRayDirection
import Langlands.Representation.RealReductive.FaceRayZeroLeviDerivativeLimit
import Langlands.Representation.RealReductive.NormalizedFaceCoefficientDerivative

/-! # Complementary split derivative expansions of tempered coefficients -/

set_option autoImplicit false

noncomputable section

open Filter Langlands.Archimedean MeasureTheory Module
open scoped InnerProductSpace Topology

namespace Langlands.RealReductive.CoefficientExpansion

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

/-- The complementary split derivatives of a tempered Hilbert matrix coefficient
on the two finite bases have compatible expansions with a common finite neutral
spectrum, independent of the interior ray. -/
def TemperedComplementarySplitDerivativesStatement : Prop :=
  CoefficientAsymptoticsStatement.{u, v} → R.IsInnerType →
  ∀ (hmin : P₀.IsMinimal) (h : P₀.StandardFace P),
    (∀ H ∈ P.openPositiveChamber, h.inclusion H ∈ P₀.closedPositiveChamber) →
    ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
      (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
      ∀ (π : HilbertRepresentation.{v, w} G), π.IsIrreducible → π.IsUnitary → IsTempered R π μ →
        ∀ (x : π.Space), x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact →
          ∀ y : harishChandraSpace R π.toFrechet,
            let f : G → ℂ := fun a => ⟪x, π.action a y.val⟫_ℂ
            ∃ B : Set P.ComplexDual, B.Finite ∧
              (∀ ν ∈ B, ∀ U : P.splitPart, (ν U).re = 0) ∧
              ∀ H ∈ P.openPositiveChamber, ∀ B' : Set P.ComplexDual, B ⊆ B' →
                HasComplementarySplitDerivativeExpansions hmin h f H B'

set_option maxHeartbeats 900000 in
theorem temperedComplementarySplitDerivatives :
    TemperedComplementarySplitDerivativesStatement (P₀ := P₀) (P := P) := by
  classical
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  intro hAsym hR hmin h hincl _ _ μ hμ π hirr hunit htemp x hx y f
  let _ : μ.IsHaarMeasure := hμ
  let Q := P₀.zeroLeviMinimalPair P hmin h.splitPart_le
  let i := zeroLeviSplitInclusion hmin h
  let V := compactTranslateSpace R f
  let ι := Fin (finrank ℂ V)
  let κ := Fin (finrank ℝ Q.splitPart)
  have hK : IsKBifiniteFunction R f := isKBifiniteFunction_coefficient π htemp.1 x y.val hx y.property.1
  obtain ⟨b, k, hk⟩ := exists_compactTranslateBasis f hK
  let e : Basis κ ℝ Q.splitPart := Module.finBasis ℝ Q.splitPart
  let yK (j : ι) := harishChandraKAction R π.toFrechet (k j).2 y
  let dy (j : ι) (q : Option κ) :=
    harishChandraRealDerivative R π.toFrechet (P₀.splitLieMap (i (q.elim 0 e))) (yK j)
  let z (j : ι) (q : Option κ) := harishChandraKAction R π.toFrechet (k j).2⁻¹ (dy j q)
  let g (j : ι) (q : Option κ) (a : G) := ⟪x, π.action a (z j q).val⟫_ℂ
  choose F₀ hch₀ hfin₀ _ hnonpos hfaces using fun (j : ι) (q : Option κ) =>
    exists_temperedCoefficientExpansion hAsym hR P₀ hmin μ π hirr hunit htemp
      x (z j q).val hx (z j q).property.1
  choose F hface hfin hreg using fun (j : ι) (q : Option κ) => hfaces j q P h
  have hle (j : ι) (q : Option κ) (ν : P.ComplexDual) (hν : ν ∈ (F j q).exponents)
      (H : P.splitPart) (hH : H ∈ P.openPositiveChamber) : (ν H).re ≤ 0 := by
    rw [(hreg j q).1] at hν
    obtain ⟨ξ, hξ, rfl⟩ := hν
    exact hnonpos j q ξ hξ _ (hincl H hH)
  let U₀ := P.regularElement
  have hU₀ : U₀ ∈ P.openPositiveChamber := fun _ hα => hα.2
  let B : Set P.ComplexDual := ⋃ j : ι, ⋃ q : Option κ, (F j q).neutralExponents U₀
  have hB : B.Finite := Set.finite_iUnion fun j => Set.finite_iUnion fun q =>
    ((F j q).finite_neutralExponents_and_realPart_gap (hfin j q) hU₀
      (fun ν hν => hle j q ν hν.1 U₀ hU₀)).1
  have hBzero (ν : P.ComplexDual) (hν : ν ∈ B) (U : P.splitPart) : (ν U).re = 0 := by
    obtain ⟨j, hν⟩ := Set.mem_iUnion.mp hν
    obtain ⟨q, hν⟩ := Set.mem_iUnion.mp hν
    exact P.realPart_eq_zero_of_mem_openPositiveChamber (hle j q ν hν.1) hU₀ hν.2 U
  refine ⟨B, hB, hBzero, ?_⟩
  intro H hH B' hBB'
  refine ⟨b, k, e, hk, fun j q => ?_⟩
  have hsub : (F j q).neutralExponents H ⊆ B' := by
    rw [(F j q).neutralExponents_eq_of_nonpos (hle j q) hH hU₀]
    exact fun ν hν => hBB' (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨q, hν⟩⟩)
  refine ⟨F₀ j q, F j q, g j q, hch₀ j q, hfin₀ j q, hreg j q, hface j q,
    hfin j q, fun ν hν => hle j q ν hν.1 H hH, hsub, ?_⟩
  intro U a s
  let Y := q.elim 0 e
  let m (t : ℝ) : P.zeroLeviSubgroup := Q.splitPartExp (U + t • Y)
  have hs : IsOpen s := Q.isOpen_openPositiveChamber.preimage
    (continuous_const.add (continuous_id.smul continuous_const))
  have hm (t : ℝ) (_ : t ∈ s) : (m t : G) = (P₀.splitPartExp (i U + t • i Y) : G) := by
    rw [← map_smul, ← map_add]
    exact (coe_zeroLeviSplitPartExp hmin h _).symm
  obtain ⟨hc, hd⟩ := normalizedFaceCoefficientDerivative (P₀ := P₀) (P := P)
    π x (yK j) (k j).1 H (i U) (i Y) m s hs hm
  have hg (p : G) : g j q (p * ((k j).2 : G)) = ⟪x, π.action p (dy j q).val⟫_ℂ := by
    have hπ : π.action (p * ((k j).2 : G)) * π.action (((k j).2⁻¹ : R.maximalCompact) : G) =
        π.action p := by
      rw [← map_mul, mul_assoc, Subgroup.coe_inv, mul_inv_cancel, mul_one]
    exact congrArg (fun A : π.Space →L[ℂ] π.Space => ⟪x, A (dy j q).val⟫_ℂ) hπ
  have ha (t : ℝ) : a t = ((k j).1, m t, (k j).2) := rfl
  have hv (r t : ℝ) : normalizedFaceValue f (a t) H r =
      normalizedFaceValue (fun p => ⟪x, π.action p (yK j).val⟫_ℂ) ((k j).1, m t, 1) H r := by
    let p : G := ((k j).1 : G) * P.splitPartExp (r • H) * (m t : G)
    rw [ha]
    simp only [normalizedFaceValue, Subgroup.coe_one, mul_one]
    change Complex.exp (↑(P.rho H * r) : ℂ) * ⟪x, π.action (p * ((k j).2 : G)) y.val⟫_ℂ =
      Complex.exp (↑(P.rho H * r) : ℂ) * ⟪x, π.action p (π.action ((k j).2 : G) y.val)⟫_ℂ
    rw [map_mul]
    rfl
  have hdv (r t : ℝ) : normalizedFaceValue (g j q) (a t) H r =
      normalizedFaceValue (fun p => ⟪x, π.action p (dy j q).val⟫_ℂ) ((k j).1, m t, 1) H r := by
    rw [ha]
    simp only [normalizedFaceValue, Subgroup.coe_one, mul_one, hg]
  exact ⟨fun r => (hc r).congr (fun t _ => hdv r t),
    fun r t ht => by
      rw [hdv]
      exact (hd r t ht).congr_of_eventuallyEq (Eventually.of_forall (hv r))⟩

end Langlands.RealReductive.CoefficientExpansion
