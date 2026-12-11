import Langlands.Representation.RealReductive.ParabolicInductionCongruence
import Langlands.Representation.RealReductive.ParabolicLeviRestriction
import Langlands.Representation.RealReductive.ParabolicRefinementDecomposition

/-! # Induction in stages through a larger zero Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

universe u v w w' i

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P S : ParabolicPair R) (hle : P.splitPart ≤ S.splitPart)

local notation "Q" => P.zeroLeviParabolic S hle
local notation "S₁" => P.refinement (P.zeroLeviParabolic S hle)

/-- The original coefficient action, read on the zero Levi of the inner pair. -/
def zeroLeviParabolicCoefficient (σ : HilbertRepresentation.{v, w} S.zeroLeviSubgroup) :
    HilbertRepresentation.{v, w} (Q).zeroLeviSubgroup where
  Space := σ.Space
  action := (sameLeviCoefficient (P.refinement_zeroLeviParabolic_splitPart S hle).symm σ).action.comp
    (P.refinementZeroLeviEquiv Q).toMonoidHom
  continuous_action := by
    have hc : Continuous (P.refinementZeroLeviEquiv Q) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    let τ := sameLeviCoefficient (P.refinement_zeroLeviParabolic_splitPart S hle).symm σ
    exact τ.continuous_action.comp ((hc.comp continuous_fst).prodMk continuous_snd)

/-- Restriction of the original exponent to the larger parabolic's split component. -/
def zeroLeviParabolicOuterParameter (ν : S.ComplexDual) : P.ComplexDual :=
  (show S.splitPart →ₗ[ℝ] ℂ from ν).comp (Submodule.inclusion hle)

/-- Restriction of the original exponent to the split component of the inner pair. -/
def zeroLeviParabolicInnerParameter (ν : S.ComplexDual) : (Q).ComplexDual :=
  (show S.splitPart →ₗ[ℝ] ℂ from ν).comp (Submodule.inclusion inf_le_left)

variable (σ : HilbertRepresentation.{v, w} S.zeroLeviSubgroup) (ν : S.ComplexDual)

local notation "σ₀" => P.zeroLeviParabolicCoefficient S hle σ
local notation "ν₀" => P.zeroLeviParabolicInnerParameter S hle ν
local notation "ν₁" => P.zeroLeviParabolicOuterParameter S hle ν

private theorem parabolicRefinementParameter_zeroLeviParabolic :
    P.parabolicRefinementParameter Q ν₀ ν₁ =
      sameSplitParameter (P.refinement_zeroLeviParabolic_splitPart S hle).symm ν := by
  apply LinearMap.ext
  intro Z
  obtain ⟨⟨X, Y⟩, rfl⟩ := (P.refinementSplitEquiv Q).surjective Z
  refine (P.parabolicRefinementParameter_apply Q ν₀ ν₁ X Y).trans ?_
  change ν (Submodule.inclusion inf_le_left X) + ν (Submodule.inclusion hle Y) = ν _
  rw [← map_add]
  congr 1

private theorem refinementCoefficient_zeroLeviParabolic :
    P.refinementCoefficient Q σ₀ =
      sameLeviCoefficient (P.refinement_zeroLeviParabolic_splitPart S hle).symm σ := by
  rfl

local notation "direct" => S.normalizedInduction σ ν
local notation "staged" => P.normalizedInduction (ParabolicPair.normalizedInduction Q σ₀ ν₀) ν₁

/-- The original induction is isometrically equivalent to first inducing
inside the larger zero Levi and then inducing to the ambient group. -/
theorem exists_zeroLeviParabolicInductionEquivalence
    (hclosed : ∀ α ∈ S.positiveRoots, 0 ≤ α (Submodule.inclusion hle P.regularElement)) :
    ∃ e : (direct).Space ≃ₗᵢ[ℂ] (staged).Space,
      ∀ g x, e ((direct).action g x) = (staged).action g (e x) := by
  let e₀ := normalizedInductionCongr
    (P.refinement_zeroLeviParabolic_splitPart S hle).symm
    (P.refinement_zeroLeviParabolic_nilradical S hle hclosed).symm σ ν
  have h₀ := normalizedInductionCongr_intertwines
    (P.refinement_zeroLeviParabolic_splitPart S hle).symm
    (P.refinement_zeroLeviParabolic_nilradical S hle hclosed).symm σ ν
  let π := ParabolicPair.normalizedInduction S₁ (P.refinementCoefficient Q σ₀)
    (P.parabolicRefinementParameter Q ν₀ ν₁)
  let hasStageEquiv (ρ : HilbertRepresentation.{v, max v w} G) : Prop :=
    ∃ e : ρ.Space ≃ₗᵢ[ℂ] (staged).Space, ∀ g x, e (ρ.action g x) = (staged).action g (e x)
  have hstage : hasStageEquiv π :=
    ⟨P.refinementEquivalence Q σ₀ ν₀ ν₁, P.refinementEquivalence_intertwines Q σ₀ ν₀ ν₁⟩
  have hπ : π = ParabolicPair.normalizedInduction S₁
      (sameLeviCoefficient (P.refinement_zeroLeviParabolic_splitPart S hle).symm σ)
      (sameSplitParameter (P.refinement_zeroLeviParabolic_splitPart S hle).symm ν) :=
    congrArg₂ (ParabolicPair.normalizedInduction S₁) (refinementCoefficient_zeroLeviParabolic P S hle σ)
      (parabolicRefinementParameter_zeroLeviParabolic P S hle ν)
  obtain ⟨e₁, h₁⟩ := (congrArg hasStageEquiv hπ).mp hstage
  refine ⟨e₀.trans e₁, fun g x => ?_⟩
  change e₁ (e₀ ((direct).action g x)) = (staged).action g (e₁ (e₀ x))
  rw [show e₀ ((direct).action g x) = _ from h₀ g x, h₁]

/-- A finite orthogonal decomposition of the inner induction lifts to the
original induction. The commutant bound implies irreducibility of the lifts. -/
theorem zeroLeviParabolicInduction_isOrthogonalSumOf_of_commutant_bound
    (hclosed : ∀ α ∈ S.positiveRoots, 0 ≤ α (Submodule.inclusion hle P.regularElement))
    {ι : Type i} [Fintype ι] (δ : ι → HilbertRepresentation.{v, w'} P.zeroLeviSubgroup)
    (hδ : ((Q).normalizedInduction σ₀ ν₀).IsOrthogonalSumOf δ)
    (hu : (direct).IsUnitary) [FiniteDimensional ℂ (direct).commutant]
    (hcount : Module.finrank ℂ (direct).commutant ≤ Fintype.card ι) :
    (direct).IsOrthogonalSumOf (fun a => P.normalizedInduction (δ a) ν₁) := by
  obtain ⟨j, hj, hjorth, hjsum⟩ := hδ
  obtain ⟨J, hJ, hJorth, hJsum⟩ :=
    P.normalizedInduction_orthogonalSum (σ := (Q).normalizedInduction σ₀ ν₀) ν₁
      δ j (fun a => (hj a).2) hjorth hjsum
  obtain ⟨e, he⟩ := P.exists_zeroLeviParabolicInductionEquivalence S hle σ ν hclosed
  let I (a : ι) : (P.normalizedInduction (δ a) ν₁).Space →ₗᵢ[ℂ] (direct).Space :=
    e.symm.toLinearIsometry.comp (J a)
  refine (direct).isOrthogonalSumOf_of_finrank_commutant_le
    (fun a => P.normalizedInduction (δ a) ν₁) hu hcount
    (fun a => ?_) I (fun a g x => ?_) (fun a b hab x y => ?_) (fun z => ?_)
  · let : Nontrivial (δ a).Space := (hj a).1.1
    exact P.nontrivial_normalizedInduction (δ a) ν₁
  · apply e.injective
    change e (e.symm (J a _)) = e ((direct).action g (e.symm (J a x)))
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
    exact hJ a g x
  · exact (e.symm.inner_map_map _ _).trans (hJorth a b hab x y)
  · obtain ⟨x, hx⟩ := hJsum (e z)
    refine ⟨x, ?_⟩
    change (∑ a, e.symm (J a (x a))) = z
    change (∑ a, J a (x a)) = e z at hx
    rw [← map_sum e.symm, hx, e.symm_apply_apply]

end Langlands.RealReductive.ParabolicPair
