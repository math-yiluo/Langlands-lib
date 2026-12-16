import Langlands.Representation.RealReductive.VoganCompactOccurrence
import Langlands.Representation.RealReductive.InductionCompactPicture
import Langlands.Representation.RealReductive.InductionNontrivial

/-! # Changing the exponent in a staged principal series -/

set_option autoImplicit false
noncomputable section
namespace Langlands.RealReductive.ParabolicPair
open Langlands.Archimedean.HarishChandraPair MeasureTheory
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace
universe u v w t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
  (ν η : P.ComplexDual)

/-- Identification of the two Hilbert spaces by restriction to the compact group. -/
def compactParameterChange :
    (P.normalizedInduction σ ν).Space ≃ₗᵢ[ℂ] (P.normalizedInduction σ η).Space :=
  LinearIsometryEquiv.ofEq _ _ (P.normalizedInductionSpace_eq σ ν η)

theorem compactParameterChange_action (k : R.maximalCompact)
    (x : (P.normalizedInduction σ ν).Space) :
    P.compactParameterChange σ ν η ((P.normalizedInduction σ ν).action k x) =
      (P.normalizedInduction σ η).action k (P.compactParameterChange σ ν η x) := by
  apply Subtype.ext
  apply Lp.ext
  exact (coeFn_normalizedInductionRep_maximalCompact (P := P) (σ := σ) (ν := ν) k x).trans
    (coeFn_normalizedInductionRep_maximalCompact (P := P) (σ := σ) (ν := η) k
      (P.compactParameterChange σ ν η x)).symm

/-- Compact occurrence persists under a change of parameter. -/
theorem occursIn_change_of_parameter (hu : σ.IsUnitary) (hi : σ.IsIrreducible)
    {μ : VoganCompactType.{u,v,t} R}
    (ho : μ.OccursIn (hilbertPairModule R (P.normalizedInduction σ ν))) :
    μ.OccursIn (hilbertPairModule R (P.normalizedInduction σ η)) := by
  obtain ⟨f,hf⟩ := ho
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! hz
    exact hf (by ext y; exact hz y)
  let π := P.normalizedInduction σ η
  let e := P.compactParameterChange σ ν η
  let incl := (harishChandraSpace R (P.normalizedInduction σ ν).toFrechet).subtype
  let g := e.toLinearEquiv.toLinearMap.comp (incl.comp f.toLinearMap)
  refine μ.occursIn_of_hilbert_intertwiner (π := π) (τ := π)
    (P.isAdmissible_normalizedInduction_of_isIrreducible σ η hu hi)
    (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
    (isHarishChandraModel_hilbertPairModule R π) g ?_ x ?_
  · intro k y
    change e (incl (f (μ.module.groupAction k y))) = _
    rw [f.isIntertwining]
    exact P.compactParameterChange_action σ ν η k (incl (f y))
  · intro he
    exact hx (Subtype.ext (e.injective (he.trans (map_zero e).symm)))

/-- Project a split exponent onto its purely imaginary part. -/
def imaginaryProjection : P.ComplexDual :=
  Complex.I • (Complex.ofRealLI.toLinearMap.comp (Complex.imLm.comp ν))

@[simp] theorem imaginaryProjection_re (X : P.splitPart) :
    (P.imaginaryProjection ν X).re = 0 := by
  change (Complex.I * ((ν X).im : ℂ)).re = 0
  simp

theorem imaginaryProjection_apply_of_re_eq_zero (X : P.splitPart) (hx : (ν X).re = 0) :
    P.imaginaryProjection ν X = ν X := by
  change Complex.I * ((ν X).im : ℂ) = ν X
  apply Complex.ext <;> simp [hx]

variable (hn : ∀ α ∈ P.positiveRoots, ∀ H, P.IsTraceDual α H → (ν H).re ≤ 0)
local notation "D" => P.unitaryStageOfNonpositive ν hn
local notation "B" => P.negRealParabolic ν
set_option quotPrecheck false in
local notation "hle" => (P.negRealParabolic_spec ν).1

theorem imaginaryProjection_inner :
    (B).zeroLeviParabolicInnerParameter P (hle) (P.imaginaryProjection ν) = (D).innerExponent := by
  apply LinearMap.ext
  intro X
  exact P.imaginaryProjection_apply_of_re_eq_zero ν (Submodule.inclusion inf_le_left X)
    (P.unitaryStageOfNonpositive_imaginary ν hn X)

set_option maxHeartbeats 700000 in
/-- With the original parabolics fixed, deleting the real part of the parameter
changes only the outer induction. -/
theorem imaginaryProjection_stages :
    let π := P.normalizedInduction σ (P.imaginaryProjection ν)
    let τ := (D).outer.normalizedInduction ((D).innerSeries σ)
      ((D).outer.imaginaryProjection (D).outerExponent)
    ∃ e : π.Space ≃ₗᵢ[ℂ] τ.Space, ∀ g x, e (π.action g x) = τ.action g (e x) := by
  have h := (B).exists_zeroLeviParabolicInductionEquivalence P (hle) σ (P.imaginaryProjection ν)
    (P.negRealParabolic_closed ν hn)
  rw [P.imaginaryProjection_inner ν hn] at h
  exact h

variable {ι : Type t} [Fintype ι]

set_option maxHeartbeats 800000 in
/-- Each outer summand has a counterpart inside the principal series with
purely imaginary exponent. All compact types of that counterpart occur in
the given summand. -/
theorem exists_imaginary_piece
    {pieces : ι → HilbertRepresentation.{v,max v w} (D).outer.zeroLeviSubgroup}
    (hu : ((D).innerSeries σ).IsUnitary) (hs : ((D).innerSeries σ).IsOrthogonalSumOf pieces)
    (a : ι) :
    let π := P.normalizedInduction σ (P.imaginaryProjection ν)
    ∃ (τ : HilbertRepresentation.{v,max v w} G) (I : τ.Space →ₗᵢ[ℂ] π.Space),
      Nontrivial τ.Space ∧ (∀ g x, I (τ.action g x) = π.action g (I x)) ∧
      ∀ μ : VoganCompactType.{u,v,0} R, μ.OccursIn (hilbertPairModule R τ) →
        μ.OccursIn (hilbertPairModule R ((D).outerSeries (pieces a))) := by
  let η := (D).outer.imaginaryProjection (D).outerExponent
  obtain ⟨e,he⟩ := P.imaginaryProjection_stages σ ν hn
  obtain ⟨j,hj,ho,ht⟩ := hs
  obtain ⟨J,hJ,_,_⟩ := (D).outer.normalizedInduction_orthogonalSum η (σ := (D).innerSeries σ)
    pieces j (fun i => (hj i).2) ho ht
  have hU : (pieces a).IsUnitary := by
    intro g x y
    rw [← (j a).inner_map_map, (hj a).2,(hj a).2,hu,(j a).inner_map_map]
  let := (hj a).1.1
  refine ⟨(D).outer.normalizedInduction (pieces a) η,e.symm.toLinearIsometry.comp (J a),
    (D).outer.nontrivial_normalizedInduction (pieces a) η,?_,fun _ =>
      (D).outer.occursIn_change_of_parameter (pieces a) η (D).outerExponent hU (hj a).1⟩
  intro g x
  apply e.injective
  change e (e.symm (J a _)) = e ((P.normalizedInduction σ (P.imaginaryProjection ν)).action g (e.symm (J a x)))
  rw [e.apply_symm_apply,he,e.apply_symm_apply]
  exact hJ a g x

end Langlands.RealReductive.ParabolicPair
