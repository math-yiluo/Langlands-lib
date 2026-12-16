import Langlands.Representation.RealReductive.VoganSplitNormalizer
import Langlands.Representation.RealReductive.VoganCompactQuotients
import Langlands.Representation.RealReductive.PositiveCartanChamber

/-! # Irreducibility of a fine compact type on the Weyl normalizer -/

noncomputable section
namespace Langlands.RealReductive
open private adjoint_mem_pSpace adjoint_trace_derivatives from
  Langlands.Representation.RealReductive.PositiveCartanChamber
open private involutionTraceForm_bracket_adjoint from
  Langlands.Representation.RealReductive.CartanOrbitMinimum
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
variable (P : ParabolicPair R)

private theorem commute_of_maximum (X D : R.lieAlgebra) (hX : X ∈ R.pSpace) (hD : D ∈ R.pSpace)
    (hm : ∀ (Z : R.realKAlgebra) (t : ℝ),
      involutionTraceForm R.dagger (R.adjoint (R.exp (t • (Z : R.lieAlgebra))) X : A) D ≤
        involutionTraceForm R.dagger (X : A) D) : ⁅X,D⁆ = 0 := by
  let Z := ⁅X,D⁆
  have hZ : Z ∈ R.realKAlgebra := by
    rw [R.mem_realKAlgebra]
    change R.dagger ((X : A) * D - (D : A) * X) = -((X : A) * D - (D : A) * X)
    rw [R.dagger.linear.map_sub,R.dagger.apply_mul,R.dagger.apply_mul,R.mem_pSpace.mp hX,
      R.mem_pSpace.mp hD,neg_sub]
  let f (t : ℝ) := involutionTraceForm R.dagger (R.adjoint (R.exp (t • Z)) X : A) D
  have hf (t : ℝ) : f t ≤ f 0 := by
    simpa only [f,zero_smul,R.exp_zero,map_one,LinearEquiv.coe_one,id_eq] using hm ⟨Z,hZ⟩ t
  have he := (show IsLocalMax f 0 from Filter.Eventually.of_forall hf).hasDerivAt_eq_zero
    ((adjoint_trace_derivatives R X Z D).1 0)
  have hdag : R.daggerLie X = X := Subtype.ext (R.mem_pSpace.mp hX)
  simp only [zero_smul,R.exp_zero,map_one,LinearEquiv.coe_one,id_eq] at he
  rw [← lie_skew Z X,NegMemClass.coe_neg,map_neg,LinearMap.neg_apply,
    involutionTraceForm_bracket_adjoint,hdag] at he
  by_contra hn
  have hp := involutionTraceForm_self_pos R.dagger_isPositive
    (show (Z : A) ≠ 0 from fun hz => hn (Subtype.ext hz))
  exact hp.ne' (neg_eq_zero.mp he)

/-- Any nonempty compact set stable under left multiplication by compact
one-parameter subgroups meets the Weyl normalizer of a minimal split part. -/
theorem exists_mem_compactWeylNormalizer (hp : P.IsMinimal) (S : Set R.maximalCompact)
    (hs : IsCompact S) (hne : S.Nonempty)
    (hm : ∀ k ∈ S, ∀ (Z : R.realKAlgebra) (t : ℝ), R.maximalCompactOneParameter Z.property t * k ∈ S) :
    ∃ k ∈ S, k ∈ P.compactWeylNormalizer := by
  let D : R.lieAlgebra := ⟨P.regular,P.splitPart_le P.regular_mem⟩
  have hD : D ∈ R.pSpace := R.mem_pSpace.mpr (P.dagger_eq P.regular P.regular_mem)
  let F (k : R.maximalCompact) := involutionTraceForm R.dagger (R.adjoint (k : G) D : A) D
  have hF : Continuous F := by
    have hu : Continuous (fun k : R.maximalCompact => R.toUnits (k : G)) :=
      R.isClosedEmbedding.continuous.comp continuous_subtype_val
    have ha : Continuous (fun k : R.maximalCompact => (R.adjoint (k : G) D : A)) := by
      simp only [R.coe_adjoint_apply]
      exact ((Units.continuous_val.comp hu).mul continuous_const).mul (Units.continuous_val.comp hu.inv)
    exact (((involutionTraceForm R.dagger).flip (D : A)).continuous_of_finiteDimensional).comp ha
  obtain ⟨k,hk,hmax⟩ := hs.exists_isMaxOn hne hF.continuousOn
  have hc : ⁅R.adjoint (k : G) D,D⁆ = 0 := by
    apply commute_of_maximum _ _ (adjoint_mem_pSpace R k hD) hD
    intro Z t
    have he : F (R.maximalCompactOneParameter Z.property t * k) ≤ F k := hmax (hm k hk Z t)
    simp only [F,Subgroup.coe_mul,map_mul,LinearEquiv.mul_apply] at he
    exact he
  have hmem (Y : R.lieAlgebra) (hy : Y ∈ R.pSpace) (he : ⁅D,Y⁆ = 0) : Y ∈ P.splitLiePart := by
    have hh := congrArg Subtype.val he
    change P.regular * (Y : A) - (Y : A) * P.regular = 0 at hh
    exact hp Y Y.property (R.mem_pSpace.mp hy) (P.regular_spec Y Y.property (sub_eq_zero.mp hh))
  have hi : R.adjoint (k : G)⁻¹ D ∈ P.splitLiePart := by
    apply hmem _ (adjoint_mem_pSpace R k⁻¹ hD)
    have he := congrArg (R.adjoint (k : G)⁻¹) hc
    rw [R.adjoint_lie,← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one,map_zero] at he
    exact he
  refine ⟨k,hk,P.mem_compactWeylNormalizer_of_mapsTo k fun X hX => hmem _
    (adjoint_mem_pSpace R k (R.mem_pSpace.mpr (P.dagger_eq X hX))) ?_⟩
  apply (R.adjoint (k : G)⁻¹).injective
  rw [R.adjoint_lie,← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one,map_zero]
  exact Subtype.ext (sub_eq_zero.mpr (P.commute _ hi X hX))

end ParabolicPair

namespace VoganCompactType
open private scaled_deriv from Langlands.Representation.RealReductive.VoganCompactDifferential
variable (μ : VoganCompactType.{u,v,w} R) (W : Submodule ℂ μ.module.Space)

/-- The compact elements carrying a given subspace into itself. -/
def preservers : Set R.maximalCompact := {k | ∀ x ∈ W, μ.module.groupAction k x ∈ W}

theorem isClosed_preservers : IsClosed (μ.preservers W) := by
  have he : μ.preservers W = {k | ∀ x ∈ W, ∀ l ∈ W.dualAnnihilator,
      l (μ.module.groupAction k x) = 0} := by
    ext k
    simp only [preservers,Set.mem_ofPred_eq,Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  rw [he]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_eq (μ.module.isGKModule.2.1 x l) continuous_const

local notation "ρ" => μ.module.groupAction
variable (X : R.realKAlgebra)
local notation "g" => R.maximalCompactOneParameter X.property
local notation "D" => μ.compactDifferential X

private theorem generalized_action_mem (hs : ∀ x ∈ W, D x ∈ W) (a : ℂ) (n : ℕ)
    (x : μ.module.Space) (hx : x ∈ W) (hn : ((D - a • 1) ^ n) x = 0) (t : ℝ) : ρ (g t) x ∈ W := by
  induction n generalizing x t with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hn
    rw [hn,map_zero]; exact W.zero_mem
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply] at hn
    have hy : (D - a • 1) x ∈ W := W.sub_mem (hs x hx) (W.smul_mem a hx)
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
    intro l hl
    have hd (s : ℝ) := scaled_deriv μ X x l a s
    have he (s : ℝ) := (W.mem_dualAnnihilator l).mp hl _ (ih _ hy hn s)
    simp only [he,mul_zero] at hd
    have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    rw [(R.isPairTangent_maximalCompactOneParameter X.property).1,map_one,Module.End.one_apply,
      (W.mem_dualAnnihilator l).mp hl _ hx,mul_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left (Complex.exp_ne_zero _)

theorem oneParameter_mem_preservers (hs : ∀ x ∈ W, D x ∈ W) (t : ℝ) : g t ∈ μ.preservers W := by
  let := μ.finite
  have hle : (⊤ : Submodule ℂ W) ≤ W.comap ((ρ (g t)).comp W.subtype) := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top ((D).restrict hs)]
    refine iSup_le fun a x hx => ?_
    change x ∈ Module.End.genEigenspace ((D).restrict hs) a ⊤ at hx
    rw [Module.End.genEigenspace_restrict] at hx
    obtain ⟨n,hn⟩ := (Module.End.mem_maxGenEigenspace D a x.val).mp hx
    exact μ.generalized_action_mem W X hs a n x x.property hn t
  exact fun x hx => hle (show (⟨x,hx⟩ : W) ∈ (⊤ : Submodule ℂ W) from trivial)

/-- For a minimal pair the normalizer and the compact differentials together
detect invariant subspaces, including across the components of the group. -/
theorem group_mem_of_normalizer {P : ParabolicPair R} (hp : P.IsMinimal)
    (hn : ∀ k ∈ P.compactWeylNormalizer, k ∈ μ.preservers W)
    (hd : ∀ Y, ∀ x ∈ W, μ.compactDifferential Y x ∈ W) (k : R.maximalCompact) : k ∈ μ.preservers W := by
  let S : Set R.maximalCompact := {j | j * k ∈ μ.preservers W}
  have hs : IsCompact S := ((μ.isClosed_preservers W).preimage
    (show Continuous (fun j : R.maximalCompact => j * k) from continuous_id.mul continuous_const)).isCompact
  have hne : S.Nonempty := by
    refine ⟨k⁻¹,?_⟩
    change k⁻¹ * k ∈ μ.preservers W
    rw [inv_mul_cancel]
    intro x hx
    rwa [map_one,Module.End.one_apply]
  have hm (j : R.maximalCompact) (hj : j ∈ S) (Y : R.realKAlgebra) (t : ℝ) :
      R.maximalCompactOneParameter Y.property t * j ∈ S := by
    intro x hx
    rw [mul_assoc,map_mul,Module.End.mul_apply]
    exact μ.oneParameter_mem_preservers W Y (hd Y) t _ (hj x hx)
  obtain ⟨j,hj,hN⟩ := P.exists_mem_compactWeylNormalizer hp S hs hne hm
  intro x hx
  have he := hn j⁻¹ (P.compactWeylNormalizer.inv_mem hN) _ (hj x hx)
  rwa [← Module.End.mul_apply,← map_mul,inv_mul_cancel_left] at he

end VoganCompactType

theorem VoganCharacterData.IsFineCompactType.normalizer_irreducible
    {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
    {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
    {μ : VoganCompactType.{u,v,w} Q.levi.group} (h : γ.IsFineCompactType Q P δ ν μ)
    (W : Submodule ℂ μ.module.Space)
    (hw : ∀ k ∈ P.compactWeylNormalizer, ∀ x ∈ W, μ.module.groupAction k x ∈ W) : W = ⊥ ∨ W = ⊤ :=
  μ.group_irreducible W (μ.group_mem_of_normalizer W h.1.isMinimal hw (h.differential_mem W hw))

end Langlands.RealReductive
