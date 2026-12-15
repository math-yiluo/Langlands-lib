import Langlands.Representation.RealReductive.FullLeviInduction
import Langlands.Representation.RealReductive.ReductiveRealizationFineLimit
import Langlands.Representation.RealReductive.ParabolicRefinementEquivalence
import Langlands.Representation.RealReductive.InductionOrthogonalSum
import Langlands.Representation.RealReductive.InnerTypeConnectedProof

/-! # Refinement by induction inside the full Levi -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open MeasureTheory
open private normalizedInductionIsometry from
  Langlands.Representation.RealReductive.InductionOrthogonalSum

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w z

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R) (ν : P.ComplexDual)

section Coefficients

variable {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,z} P.zeroLeviSubgroup}
  (e : σ.Space ≃ₗᵢ[ℂ] τ.Space) (he : ∀ m x, e (σ.action m x) = τ.action m (e x))

include he in
private theorem surjective_inductionIsometry :
    Function.Surjective (normalizedInductionIsometry P ν e.toLinearIsometry he) := by
  have hi : ∀ m x, e.symm (τ.action m x) = σ.action m (e.symm x) := by
    intro m x
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  let a := e.toLinearIsometry.toContinuousLinearMap
  let b := e.symm.toLinearIsometry.toContinuousLinearMap
  intro f
  let g := P.normalizedInductionMap ν b hi f
  refine ⟨g, Subtype.ext ?_⟩
  apply Lp.ext
  change (P.normalizedInductionMap ν a he g).val =ᵐ[R.maximalCompactHaar] f.val
  filter_upwards [P.coeFn_normalizedInductionMap ν a he g,
    P.coeFn_normalizedInductionMap ν b hi f] with k hk hk'
  rw [hk, show g.val k = b (f.val k) from hk']
  exact e.apply_symm_apply _

/-- Isometric equivalence of coefficients induces isometric equivalence at any exponent. -/
def normalizedInductionCoeffEquiv :
    P.normalizedInductionSpace σ ν ≃ₗᵢ[ℂ] P.normalizedInductionSpace τ ν :=
  LinearIsometryEquiv.ofSurjective (normalizedInductionIsometry P ν e.toLinearIsometry he)
    (P.surjective_inductionIsometry ν e he)

theorem normalizedInductionCoeffEquiv_intertwines (g : G) (f : P.normalizedInductionSpace σ ν) :
    P.normalizedInductionCoeffEquiv ν e he (P.normalizedInductionRep σ ν g f) =
      P.normalizedInductionRep τ ν g (P.normalizedInductionCoeffEquiv ν e he f) :=
  P.normalizedInductionMap_intertwines ν e.toLinearIsometry.toContinuousLinearMap he g f

end Coefficients

variable (Q : ParabolicPair P.leviGroup)
  (δ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup) (η : Q.ComplexDual)

local notation "T" => P.sliceParabolic Q
local notation "D" => P.refinement (T)
local notation "δ₀" => P.sliceCoefficient Q δ
local notation "η₀" => P.sliceExponent Q η
local notation "δ'" => P.refinementCoefficient (T) (δ₀)
local notation "ν'" => P.parabolicRefinementParameter (T) (η₀) ν

/-- Refine the outer induction along the sliced pair after an isometric identification
of the full Levi coefficient with an induced representation. -/
theorem fullLeviRefinement_equivalence (π : HilbertRepresentation.{v,z} P.leviSubgroup)
    (e : π.Space ≃ₗᵢ[ℂ] (Q.normalizedInduction δ η).Space)
    (he : ∀ g x, e (π.action g x) = (Q.normalizedInduction δ η).action g (e x)) :
    ∃ E : (P.normalizedInduction (π.restrictToZeroLevi P) ν).Space ≃ₗᵢ[ℂ]
        ((D).normalizedInduction (δ') (ν')).Space,
      ∀ g f, E ((P.normalizedInduction (π.restrictToZeroLevi P) ν).action g f) =
        ((D).normalizedInduction (δ') (ν')).action g (E f) := by
  let σ := π.restrictToZeroLevi P
  let τ := (T).normalizedInduction (δ₀) (η₀)
  let i : P.zeroLeviSubgroup →* P.leviSubgroup := Subgroup.inclusion fun _ h => h.1
  let a : σ.Space ≃ₗᵢ[ℂ] τ.Space := e.trans (P.sliceInductionEquivalence Q δ η)
  have ha : ∀ g x, a (σ.action g x) = τ.action g (a x) := by
    intro g x
    exact (congrArg (P.sliceInductionEquivalence Q δ η) (he (i g) x)).trans
      (P.sliceInductionEquivalence_intertwines Q δ η g (e x))
  let b := P.normalizedInductionCoeffEquiv ν a ha
  let c := P.refinementEquivalence (T) (δ₀) (η₀) ν
  refine ⟨b.trans c.symm, fun g f => ?_⟩
  change c.symm (b (P.normalizedInductionRep σ ν g f)) =
    (D).normalizedInductionRep (δ') (ν') g (c.symm (b f))
  apply c.injective
  rw [c.apply_symm_apply]
  exact (P.normalizedInductionCoeffEquiv_intertwines ν a ha g f).trans
    ((congrArg (P.normalizedInductionRep τ ν g) (c.apply_symm_apply (b f)).symm).trans
      (P.refinementEquivalence_intertwines (T) (δ₀) (η₀) ν g (c.symm (b f))).symm)

theorem fullLeviRefinement_fine (hf : Q.IsFineBasicData δ η) :
    (D).IsFineBasicData (δ') (ν') :=
  Q.isFineBasicData_toUnitsEquiv (D)
    (P.fullLeviPairZeroEquiv Q (D) (P.refinement_sliceParabolic_splitPart Q))
    (fun _ => rfl) rfl hf (ν')

theorem fullLeviRefinement_outer (X : (D).splitPart) (Y : P.splitPart) (h : (X : A) = Y) :
    (ν') X = ν Y := by
  have he : X = P.refinementSplitEquiv (T) (0, Y) := by
    apply Subtype.ext
    rw [P.coe_refinementSplitEquiv, Submodule.coe_zero, zero_add, h]
  rw [he, P.parabolicRefinementParameter_apply, map_zero, zero_add]

theorem fullLeviRefinement_imaginary (hη : ∀ H, (η H).re = 0)
    (X : (D).splitPart) (hx : (X : A) ∈ (D).splitPartInZeroLevi P) : ((ν') X).re = 0 := by
  obtain ⟨Y, hy, he⟩ := hx.2
  have hm : (X : A) ∈ P.zeroLevi.lieAlgebra := by
    rw [← he]
    exact P.mem_zeroLevi_lieAlgebra.mpr ⟨Y.prop, hy⟩
  have hs : (X : A) ∈ Q.splitPart := by rw [← P.refinement_sliceParabolic_splitPart Q]; exact X.prop
  let Z : (T).splitPart := ⟨X, hs, (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hm).2⟩
  have he' : X = P.refinementSplitEquiv (T) (Z, 0) := by
    apply Subtype.ext
    rw [P.coe_refinementSplitEquiv, Submodule.coe_zero, add_zero]
  rw [he', P.parabolicRefinementParameter_apply, map_zero, add_zero]
  exact hη ⟨X, hs⟩

/-- Induction from the restriction of a fine basic full Levi representation is fine basic
in the ambient group. The new exponent agrees with the outer exponent and has zero real
part along the additional split directions. -/
theorem exists_fineBasicRefinement (hR : R.IsConnectedRealPoints)
    (π : HilbertRepresentation.{v,z} P.leviSubgroup)
    (hf : Q.IsFineBasicData δ η) (hη : ∀ H, (η H).re = 0)
    (e : π.Space ≃ₗᵢ[ℂ] (Q.normalizedInduction δ η).Space)
    (he : ∀ g x, e (π.action g x) = (Q.normalizedInduction δ η).action g (e x)) :
    ∃ (P' : ParabolicPair R) (δ₁ : HilbertRepresentation.{v,w} P'.zeroLeviSubgroup)
      (ξ : P'.ComplexDual),
      P'.parabolicSubgroup ≤ P.parabolicSubgroup ∧ P.splitPart ≤ P'.splitPart ∧
      P'.IsFineBasicData δ₁ ξ ∧
      (∀ X : P'.splitPart, (X : A) ∈ P'.splitPartInZeroLevi P → (ξ X).re = 0) ∧
      (∀ (X : P'.splitPart) (Y : P.splitPart), (X : A) = (Y : A) → ξ X = ν Y) ∧
      (P.normalizedInduction (π.restrictToZeroLevi P) ν).IsEquivalent
        (P'.normalizedInduction δ₁ ξ) := by
  obtain ⟨E, hE⟩ := P.fullLeviRefinement_equivalence ν Q δ η π e he
  exact ⟨(D), (δ'), (ν'), P.refinement_parabolicSubgroup_le (T)
    (connectedRealPointsInnerType A G R hR), le_sup_right,
    P.fullLeviRefinement_fine ν Q δ η hf, P.fullLeviRefinement_imaginary ν Q η hη,
    P.fullLeviRefinement_outer ν Q η, E.toContinuousLinearEquiv, hE⟩

end Langlands.RealReductive.ParabolicPair
