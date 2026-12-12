import Langlands.Representation.RealReductive.InvariantIntegralJumpRelationReductionStatement
import Langlands.Representation.RealReductive.CayleyTransformCartan
import Langlands.Representation.RealReductive.RhoCoverOneSidedLimits

/-!
# Proof of the reduction of the jump relation to the jump identity

The module proves `InvariantIntegralJumpRelationReductionStatement`: the regularity theorem
`InvariantIntegralRegularityStatement` and the jump identity
`InvariantIntegralJumpIdentityStatement` imply Harish-Chandra's jump relation
`InvariantIntegralJumpRelationStatement`. The algebraic data are those of
`Langlands.Representation.RealReductive.CayleyTransformCartan`: a normalized root plane
`(T, U, V)` exists, the Cayley transform is `𝔥' = ker α ⊕ ℝ V` (`cayleyCartan`), `V' = V` and
`κ(Y) = Y − Im α(Y) T` (`cayleyProjection`). The one-sided limits come from
`Langlands.Representation.RealReductive.RhoCoverOneSidedLimits`, with the bound on
`∂(T :: u) E` given by the Schwartz bound of the regularity theorem at weight `0`; the jump
identity then computes their difference.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v

/-- **Reduction of the jump relation to the jump identity** (Bouaziz 1994, §3.2, the jump data
and condition I3, printed pp. 579–580). -/
theorem invariantIntegralJumpRelationReduction :
    InvariantIntegralJumpRelationReductionStatement.{u, v} := by
  intro hReg hId 𝔸 _ _ _ _ _ G _ _ _ R hR 𝔥 h𝔥 α hα
  have hαi : R.IsImaginaryCartanRoot 𝔥 α := hα.1
  refine ⟨exists_normalizedNoncompactCartanRootPlane_of_isThetaStableCartan h𝔥 hα, ?_⟩
  intro T U V hT hUV hTUV
  let V' : R.cartanZeroLieAlgebra (cayleyCartan h𝔥.1 hUV) :=
    ⟨(V : 𝔸), right_mem_cartanZeroLieAlgebra_cayleyCartan h𝔥.1 hαi hUV⟩
  let κ := cayleyProjection h𝔥.1 hαi hUV hT
  have hmem : ∀ X : R.lieAlgebra, X ∈ cayleyCartan h𝔥.1 hUV ↔
      ∃ Z : 𝔥, α Z = 0 ∧ ∃ b : ℝ, X = (Z : R.lieAlgebra) + b • V :=
    fun _ => mem_cayleyCartan h𝔥.1 hUV
  have h𝔥' := isThetaStableCartan_cayleyCartan h𝔥 hαi hUV
  refine ⟨cayleyCartan h𝔥.1 hUV, V', κ, hmem, rfl, coe_cayleyProjection h𝔥.1 hαi hUV hT, h𝔥',
    splitRank_cayleyCartan h𝔥 hαi hUV, ?_⟩
  intro P hP x hxα hxβ
  refine ⟨mem_cartanSubgroup_cayleyCartan h𝔥 hαi hUV _ hxα, ?_⟩
  intro P' hP' x' hx'
  have hx'reg : x' ∈ R.rhoCoverImaginaryRegularSet (cayleyCartan h𝔥.1 hUV) P' :=
    fun _ _ hβ' => cartanRootCharacter_cayleyCartan_ne_one h𝔥 hαi hUV hP _ hxβ _ hx' hβ'
  refine ⟨hx'reg, ?_⟩
  intro d μ _ μH _ _ ν μH' _ _ ν' hcomp hcomp'
  obtain ⟨c, hc0, hjump⟩ := hId 𝔸 G R hR 𝔥 h𝔥 α hα T U V hT hUV hTUV (cayleyCartan h𝔥.1 hUV)
    V' κ hmem rfl (coe_cayleyProjection h𝔥.1 hαi hUV hT) h𝔥' P hP x hxα hxβ P' hP' x' hx'
    hx'reg d μ μH ν μH' ν' hcomp hcomp'
  refine ⟨c, hc0, fun f hf E' hE' hE'F word => ?_⟩
  -- the one-sided limits, from the Schwartz bound of the regularity theorem at weight `0`
  have hPr : ∀ β ∈ P, R.IsCartanRoot 𝔥 β := fun β hβ => (hP.1 β).mpr (Or.inl hβ)
  obtain ⟨-, hext, hbd, -⟩ := hReg 𝔸 G R hR 𝔥 h𝔥 P hP d μ μH ν hcomp
  obtain ⟨E, hE, hEF⟩ := hext f hf
  obtain ⟨C, n, left, right, r, hC⟩ := hbd (T :: word) 0 le_rfl
  have hfin : R.rhoCoverSchwartzSeminorm 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) (T :: word) 0
      E < ⊤ :=
    lt_of_le_of_lt (hC f hf E hE hEF) (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.sum_lt_top.mpr fun i _ => schwartzDerivativeSeminorm_lt_top hf _ _ _))
  obtain ⟨L₁, L₂, h₁, h₂⟩ := exists_tendsto_rhoCoverIteratedDerivative_of_wall hR h𝔥 hPr
    (R.invariantIntegral 𝔥 P ν f) E x hαi T hT hxα hxβ word hE hEF
    (exists_norm_le_of_rhoCoverSchwartzSeminorm_lt_top hfin)
  exact ⟨L₁, L₂, h₁, h₂, hjump f hf E' hE' hE'F word L₁ L₂ h₁ h₂⟩

end Langlands.RealReductive
