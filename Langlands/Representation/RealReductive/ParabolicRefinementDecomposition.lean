import Langlands.Representation.RealReductive.HilbertCommutantCount
import Langlands.Representation.RealReductive.InductionNontrivial
import Langlands.Representation.RealReductive.InductionOrthogonalSum
import Langlands.Representation.RealReductive.ParabolicRefinementEquivalence

/-! # Orthogonal decomposition after parabolic refinement -/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace Langlands.RealReductive.ParabolicPair

universe u v w w' i

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)

/-- Split exponents of the refinement decompose into the exponents on the inner and outer
split directions. -/
def refinementParameterEquiv :
    (Q.ComplexDual × P.ComplexDual) ≃ₗ[ℂ] (P.refinement Q).ComplexDual where
  toFun ν := P.parabolicRefinementParameter Q ν.1 ν.2
  invFun ν :=
    ((show (P.refinement Q).splitPart →ₗ[ℝ] ℂ from ν).comp
        ((P.refinementSplitEquiv Q).toLinearMap.comp (LinearMap.inl ℝ _ _)),
      (show (P.refinement Q).splitPart →ₗ[ℝ] ℂ from ν).comp
        ((P.refinementSplitEquiv Q).toLinearMap.comp (LinearMap.inr ℝ _ _)))
  left_inv ν := by
    rcases ν with ⟨νQ, νP⟩
    apply Prod.ext
    · apply LinearMap.ext
      intro X
      change P.parabolicRefinementParameter Q νQ νP (P.refinementSplitEquiv Q (X, 0)) = νQ X
      rw [parabolicRefinementParameter_apply, map_zero, add_zero]
    · apply LinearMap.ext
      intro Y
      change P.parabolicRefinementParameter Q νQ νP (P.refinementSplitEquiv Q (0, Y)) = νP Y
      rw [parabolicRefinementParameter_apply, map_zero, zero_add]
  right_inv ν := by
    apply LinearMap.ext
    intro Z
    obtain ⟨⟨X, Y⟩, rfl⟩ := (P.refinementSplitEquiv Q).surjective Z
    refine (P.parabolicRefinementParameter_apply Q _ _ X Y).trans ?_
    change ν (P.refinementSplitEquiv Q (X, 0)) + ν (P.refinementSplitEquiv Q (0, Y)) =
      ν (P.refinementSplitEquiv Q (X, Y))
    rw [← map_add, ← map_add]
    exact congrArg (fun z : Q.splitPart × P.splitPart => ν (P.refinementSplitEquiv Q z))
      (Prod.ext (add_zero X) (zero_add Y))
  map_add' ν μ := by
    apply LinearMap.ext
    intro Z
    obtain ⟨⟨X, Y⟩, rfl⟩ := (P.refinementSplitEquiv Q).surjective Z
    change P.parabolicRefinementParameter Q (ν.1 + μ.1) (ν.2 + μ.2) _ =
      P.parabolicRefinementParameter Q ν.1 ν.2 _ + P.parabolicRefinementParameter Q μ.1 μ.2 _
    simp only [parabolicRefinementParameter_apply]
    change (ν.1 X + μ.1 X) + (ν.2 Y + μ.2 Y) = (ν.1 X + ν.2 Y) + (μ.1 X + μ.2 Y)
    exact add_add_add_comm _ _ _ _
  map_smul' c ν := by
    apply LinearMap.ext
    intro Z
    obtain ⟨⟨X, Y⟩, rfl⟩ := (P.refinementSplitEquiv Q).surjective Z
    change P.parabolicRefinementParameter Q (c • ν.1) (c • ν.2) _ =
      c * P.parabolicRefinementParameter Q ν.1 ν.2 _
    simp only [parabolicRefinementParameter_apply]
    change c * ν.1 X + c * ν.2 Y = c * (ν.1 X + ν.2 Y)
    exact (mul_add _ _ _).symm

/-- The outer exponent is the restriction to the outer split direction. -/
theorem refinementParameterEquiv_symm_snd_apply (ν : (P.refinement Q).ComplexDual)
    (Y : P.splitPart) :
    ((P.refinementParameterEquiv Q).symm ν).2 Y = ν (P.refinementSplitEquiv Q (0, Y)) :=
  rfl

/-- The inner exponent is the restriction to the inner split direction. -/
theorem refinementParameterEquiv_symm_fst_apply (ν : (P.refinement Q).ComplexDual)
    (X : Q.splitPart) :
    ((P.refinementParameterEquiv Q).symm ν).1 X = ν (P.refinementSplitEquiv Q (X, 0)) :=
  rfl

variable (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup)
  (νQ : Q.ComplexDual) (νP : P.ComplexDual)

local notation "direct" => ParabolicPair.normalizedInduction (P.refinement Q)
  (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q νQ νP)

set_option maxHeartbeats 800000 in
/-- The orthogonal sum at the inner stage induces an orthogonal sum for the refining parabolic.
A commutant dimension bound by the number of terms forces the induced pieces to be
irreducible. -/
theorem refinementInduction_isOrthogonalSumOf_of_commutant_bound
    {ι : Type i} [Fintype ι] (δ : ι → HilbertRepresentation.{v, w'} P.zeroLeviSubgroup)
    (hδ : (Q.normalizedInduction σ νQ).IsOrthogonalSumOf δ)
    (hdirect : (direct).IsUnitary) [FiniteDimensional ℂ (direct).commutant]
    (hcount : Module.finrank ℂ (direct).commutant ≤ Fintype.card ι) :
    (direct).IsOrthogonalSumOf (fun a => P.normalizedInduction (δ a) νP) := by
  obtain ⟨j, hj, horth, hsum⟩ := hδ
  obtain ⟨J, hJ, hJorth, hJsum⟩ :=
    P.normalizedInduction_orthogonalSum (σ := Q.normalizedInduction σ νQ) νP
      δ j (fun a => (hj a).2) horth hsum
  let e := P.refinementEquivalence Q σ νQ νP
  let I (a : ι) : (P.normalizedInduction (δ a) νP).Space →ₗᵢ[ℂ] (direct).Space :=
    e.symm.toLinearIsometry.comp (J a)
  refine (direct).isOrthogonalSumOf_of_finrank_commutant_le
    (fun a => P.normalizedInduction (δ a) νP) hdirect hcount
    (fun a => ?_) I (fun a g x => ?_) (fun a b hab x y => ?_) (fun z => ?_)
  · let : Nontrivial (δ a).Space := (hj a).1.1
    exact P.nontrivial_normalizedInduction (δ a) νP
  · apply e.injective
    have h := P.refinementEquivalence_intertwines Q σ νQ νP g (I a x)
    exact (e.apply_symm_apply _).trans ((hJ a g x).trans
      ((congrArg ((P.normalizedInduction (Q.normalizedInduction σ νQ) νP).action g)
        (e.apply_symm_apply (J a x)).symm).trans h.symm))
  · exact (e.symm.inner_map_map _ _).trans (hJorth a b hab x y)
  · obtain ⟨x, hx⟩ := hJsum (e z)
    refine ⟨x, ?_⟩
    change (∑ a, e.symm (J a (x a))) = z
    exact (map_sum e.symm _ _).symm.trans ((congrArg e.symm hx).trans (e.symm_apply_apply z))

end Langlands.RealReductive.ParabolicPair
