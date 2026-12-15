import Langlands.Representation.RealReductive.CuspidalImaginaryDeformation
import Langlands.Representation.RealReductive.CuspidalStagesOuterConjugacy
import Langlands.Representation.RealReductive.CuspidalStagesEquivalence

/-! # Induction in stages along the imaginary deformation -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open ParabolicPair

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup} {ν : P.ComplexDual}

open private refined_split refined_nilradical refined_parameter refined_coefficient from
  Langlands.Representation.RealReductive.CuspidalStagesEquivalence

namespace CuspidalInductionStages

variable (d : CuspidalInductionStages P δ ν)

local notation "B" => d.refiningParabolic
local notation "Q" => d.leviParabolic
local notation "T" => sliceParabolic (B) (Q)
local notation "D" => refinement (B) (T)
local notation "σ" => refinementCoefficient (B) (T) (sliceCoefficient (B) (Q) d.onLevi)

variable (t : ℕ)

/-- The full induction with the imaginary deformation of the total parameter. -/
def deformedPrincipal : HilbertRepresentation.{v, max v w} G :=
  d.fullParabolic.normalizedInduction d.onFull (d.fullParabolic.imaginaryDeformation d.fullExponent t)

local notation "η" => imaginaryDeformation (B) d.refiningExponent t
local notation "ξ" => parabolicRefinementParameter (B) (T) (sliceExponent (B) (Q) d.leviExponent) (η)
local notation "I" => normalizedInduction (Q) d.onLevi d.leviExponent
local notation "J" => normalizedInduction (B) (HilbertRepresentation.restrictToZeroLevi (B) (I)) (η)
local notation "F" => d.deformedPrincipal t

private theorem parameter_deformation : sameSplitParameter (refined_split d) (ξ) =
    d.fullParabolic.imaginaryDeformation d.fullExponent t := by
  have he := refined_parameter d
  rw [← he]
  apply DFunLike.ext
  intro H
  let X := LinearEquiv.ofEq _ _ (refined_split d).symm H
  rw [imaginaryDeformation_apply]
  change (ξ) X = Complex.I * ((↑((((B).parabolicRefinementParameter (T)
    ((B).sliceExponent (Q) d.leviExponent) d.refiningExponent) X).im + (t : ℝ) *
    (((B).parabolicRefinementParameter (T) ((B).sliceExponent (Q) d.leviExponent)
      d.refiningExponent) X).re)) : ℂ)
  obtain ⟨⟨Y, Z⟩, h⟩ := ((B).refinementSplitEquiv (T)).surjective X
  have hi : (((B).sliceExponent (Q) d.leviExponent) Y).re = 0 := d.imaginary ⟨Y, Y.prop.1⟩
  rw [← h, parabolicRefinementParameter_apply, parabolicRefinementParameter_apply]
  apply Complex.ext <;> simp [hi, imaginaryDeformation_apply, add_assoc]

private theorem deformed_equivalence :
    ∃ E : (J).Space ≃ₗᵢ[ℂ] (F).Space, ∀ g x, E ((J).action g x) = (F).action g (E x) := by
  obtain ⟨a, ha⟩ := (B).fullLeviRefinement_equivalence (η) (Q) d.onLevi
    d.leviExponent (I) (.refl ℂ _) (fun _ _ => rfl)
  let b := normalizedInductionCongr (refined_split d) (refined_nilradical d) (σ) (ξ)
  have hb := normalizedInductionCongr_intertwines (refined_split d) (refined_nilradical d) (σ) (ξ)
  obtain ⟨e, he⟩ := refined_coefficient d
  let μ := d.fullParabolic.imaginaryDeformation d.fullExponent t
  suffices ∀ ζ : d.fullParabolic.ComplexDual, ζ = μ →
      ∃ c : (d.fullParabolic.normalizedInduction (sameLeviCoefficient (refined_split d) (σ)) ζ).Space ≃ₗᵢ[ℂ]
        (F).Space, ∀ g x, c ((d.fullParabolic.normalizedInduction
          (sameLeviCoefficient (refined_split d) (σ)) ζ).action g x) = (F).action g (c x) by
    obtain ⟨c, hc⟩ := this _ (d.parameter_deformation t)
    refine ⟨(a.trans b).trans c, fun g x => ?_⟩
    exact (congrArg (fun y => c (b y)) (ha g x)).trans
      ((congrArg c (hb g (a x))).trans (hc g (b (a x))))
  rintro _ rfl
  exact ⟨d.fullParabolic.normalizedInductionCoeffEquiv μ e he,
    d.fullParabolic.normalizedInductionCoeffEquiv_intertwines μ e he⟩

end CuspidalInductionStages

namespace CuspidalInductionSummands

variable {δ₁ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup}
  {d : CuspidalInductionStages P δ₁ ν} (S : CuspidalInductionSummands d)
  (i : Fin S.count) (t : ℕ)

local notation "B" => d.refiningParabolic
local notation "I" => normalizedInduction d.leviParabolic d.onLevi d.leviExponent
local notation "η" => imaginaryDeformation (B) d.refiningExponent t
local notation "F" => d.deformedPrincipal t

/-- Deform only the exponent of the outer induction, retaining the Levi summand. -/
def deformedInduce : HilbertRepresentation.{v, max v w} G :=
  (B).normalizedInduction (S.outerCoefficient i) (η)

theorem deformed_embedding :
    ∃ e : (S.deformedInduce i t).Space →ₗᵢ[ℂ] (F).Space,
      ∀ g x, e ((S.deformedInduce i t).action g x) = (F).action g (e x) := by
  let pieces := fun a => (S.representation a).restrictToZeroLevi (B)
  let σ := (I).restrictToZeroLevi (B)
  let inclusion : (B).zeroLeviSubgroup →* (B).leviSubgroup := Subgroup.inclusion fun _ h => h.1
  have hspan := exists_eq_sum_of_iSup_range_eq_top (π := I) (τ := S.representation)
    S.embedding S.spans
  obtain ⟨j, hj, _, _⟩ := (B).normalizedInduction_orthogonalSum (η)
    (σ := σ) pieces S.embedding (fun a m => S.intertwines a (inclusion m)) S.orthogonal hspan
  obtain ⟨E, hE⟩ := d.deformed_equivalence t
  exact ⟨E.toLinearIsometry.comp (j i), fun g x =>
    (congrArg E (hj i g x)).trans (hE g (j i x))⟩

end CuspidalInductionSummands
end Langlands.RealReductive
