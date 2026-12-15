import Langlands.Representation.RealReductive.VoganCommonCompactCartan
import Langlands.Representation.RealReductive.CompactGradingNormalizer
import Langlands.Representation.RealReductive.Vogan.CoinductionInStages
import Langlands.Representation.RealReductive.PairCompatibleProof

/-! # The geometric Levi projection and the nilradical action -/

noncomputable section
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair RealReductiveGroup RealGrading
open scoped TensorProduct
open private complexLieConj complexLieConj_tmul from
  Langlands.Representation.RealReductive.CartanRootComplexConjugation
open private conj_mem_opposite from Langlands.Representation.RealReductive.CompactGradingNormalizer
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

theorem mem_levi_of_real (X : R.lieAlgebra) (hx : (1 : ℂ) ⊗ₜ[ℝ] X ∈ Q.lie) :
    (X : A) ∈ Q.levi.group.lieAlgebra := by
  let Z := Q.compactGrading.choose
  have h : (1 : ℂ) ⊗ₜ[ℝ] X ∈ R.compactGradingParabolic Z := by
    change (1 : ℂ) ⊗ₜ[ℝ] X ∈ nonnegativePart (LieAlgebra.ad ℂ _ Q.gradingElement)
    rwa [Q.grading_nonnegative]
  have hh : (1 : ℂ) ⊗ₜ[ℝ] X ∈ nonnegativeLie (-Q.gradingElement) := by
    have hh := conj_mem_opposite R Z h
    rwa [complexLieConj_tmul,map_one] at hh
  have he : ⁅Q.gradingElement,(1 : ℂ) ⊗ₜ[ℝ] X⁆ = 0 := by
    apply Submodule.disjoint_def.mp (disjoint_positivePart_nonnegativePart_neg Q.gradingElement) _
      (ad_mem_positivePart h)
    have hm : Q.gradingElement ∈ nonnegativeLie (-Q.gradingElement) := by
      simpa using (nonnegativeLie (-Q.gradingElement)).neg_mem
        (mem_nonnegativeLie_self (-Q.gradingElement))
    exact (nonnegativeLie (-Q.gradingElement)).lie_mem hm hh
  apply (Q.grading_commutes_iff X).mp
  rw [gradingElement,LieAlgebra.ExtendScalars.bracket_tmul,mul_one] at he
  have he' := congrArg (R.complexLieAlgebraCoefficient Complex.imLm) he
  rwa [complexLieAlgebraCoefficient_tmul,map_zero,show Complex.imLm Complex.I = 1 from rfl,
    one_smul] at he'

/-- The projection for inflating a Levi module to the theta-stable parabolic. -/
def projectionMap : Q.parabolicPair.RelativePairHom Q.levi.group.harishChandraPair where
  groupHom := MonoidHom.id _
  lieHom := Q.projection
  map_kAlgebra := by
    rintro _ ⟨Y,hY,rfl⟩
    change Q.projection ⟨_, Q.leviInLie Y⟩ ∈ Q.levi.group.kAlgebra
    rwa [Q.projectionOnLevi]
  map_ad k X := by
    have h : Q.parabolicPair.ad k X = ⟨R.complexAdjoint (k : R.complexLieNormalizer Q.lie) X,
        (k.1.2 (X : R.complexLieAlgebra)).mpr X.2⟩ :=
      Subtype.ext (pairAdjoint_eq_complexAdjoint (Q.levi.compactInclusion k) X)
    rw [h]
    exact Q.projectionAd k X

theorem projectionMap_isGeometric : Q.projectionMap.IsGeometric := by
  refine ⟨continuous_id,?_⟩
  intro γ X h
  change R.IsPairTangent (fun t => Q.levi.compactInclusion (γ t)) X at h
  obtain ⟨h0,Y,he,hd⟩ := h
  let Y' : Q.levi.group.lieAlgebra := ⟨Y, Q.mem_levi_of_real Y (he ▸ X.property)⟩
  change Q.levi.group.IsPairTangent γ (Q.projection X)
  refine ⟨Subtype.ext (Subtype.ext (congrArg (fun k : R.maximalCompact => (k : G)) h0)),Y',?_,?_⟩
  · exact (congrArg Q.projection (show X = Q.leviToLie ((1 : ℂ) ⊗ₜ[ℝ] Y') from
      Subtype.ext he)).trans (Q.projectionOnLevi _)
  · rw [Q.levi.toUnits_eq]
    exact hd

/-- Inflation to the parabolic before applying the determinant twist. -/
def inflate (W : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair) :
    ModuleRep.{v,u,w} Q.parabolicPair := W.restrictAlong Q.projectionMap Q.projectionMap_isGeometric

local notation "U" => Q.nilradical

/-- The compact Levi action on the full nilradical. -/
def nilAction : Representation ℂ Q.levi.group.maximalCompact (U) :=
  Q.parabolicPair.ad.subrepresentation (U) Q.ad_mem_nilradical

/-- The adjoint Lie action of the parabolic on its nilradical. -/
def nilLieAction : Q.lie →ₗ⁅ℂ⁆ Module.End ℂ (U) where
  toFun X := (LieAlgebra.ad ℂ Q.lie X).restrict (Q.lie_mem_nilradical X)
  map_add' X Y := by ext1 x; exact Subtype.ext (congrArg (fun D : Module.End ℂ Q.lie => D x)
    (map_add (LieAlgebra.ad ℂ Q.lie) X Y))
  map_smul' c X := by ext1 x; exact Subtype.ext (congrArg (fun D : Module.End ℂ Q.lie => D x)
    (map_smul (LieAlgebra.ad ℂ Q.lie) c X))
  map_lie' {X Y} := by ext1 x; exact Subtype.ext (congrArg (fun D : Module.End ℂ Q.lie => D x)
    (LieHom.map_lie (LieAlgebra.ad ℂ Q.lie) X Y))

/-- The full nilradical as a module of the parabolic pair. -/
def nilModule : ModuleRep.{v,u,u} Q.parabolicPair where
  Space := U
  groupAction := Q.nilAction
  lieAction := Q.nilLieAction
  isGKModule := by
    refine ⟨fun x => ?_,fun x l => ?_,fun γ X h x l => ?_,fun k X x => ?_⟩
    · change Module.Finite ℂ (Langlands.FiniteVectors.orbitSpan Q.nilAction x)
      infer_instance
    · obtain ⟨φ,hφ⟩ := LinearMap.exists_extend l
      obtain ⟨ψ,hψ⟩ := LinearMap.exists_extend (p := Q.lie.toSubmodule) φ
      rw [← hφ,← hψ]
      exact (R.continuous_apply_complexAdjoint ψ (x.val : R.complexLieAlgebra)).comp
        (continuous_subtype_val.comp Q.levi.continuous_compactInclusion)
    · obtain ⟨φ,hφ⟩ := LinearMap.exists_extend l
      obtain ⟨ψ,hψ⟩ := LinearMap.exists_extend (p := Q.lie.toSubmodule) φ
      rw [← hφ,← hψ]
      exact R.harishChandraPair_isCompatible.hasDerivAt_ad
        (fun t => Q.levi.compactInclusion (γ t)) X h x.val ψ
    · exact Subtype.ext (Q.parabolicPair.ad_lie k X x)

end Langlands.RealReductive.VoganThetaParabolic
