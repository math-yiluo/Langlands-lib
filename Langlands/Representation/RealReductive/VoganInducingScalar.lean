import Langlands.Representation.RealReductive.VoganBottomSeparation
import Langlands.Representation.RealReductive.VoganFineCoverage
import Langlands.Representation.RealReductive.VoganCharacterOccurrence

/-! # The grading scalar on the inducing principal series and its summands -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganCharacterData
open Langlands.Archimedean HarishChandraPair LieAlgebra
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w t i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
local notation "L" => Q.levi.group
local notation "Z" => γ.compactGradingPoint

/-- The compact grading element acts by its inducing scalar throughout the Levi module. -/
def HasGradingScalar (γ : VoganCharacterData R) (Q : VoganThetaParabolic R)
    (W : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair) : Prop :=
  ∀ Y : Q.levi.group.kAlgebra, Q.compactLieInclusion Y = γ.compactGradingPoint →
    ∀ y, W.lieAction Y.val y = γ.leviScalar Q Y.val • y

variable {ι : Type i} [Fintype ι]
  {W : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair}
  {M : ι → ModuleRep.{v,u,w} Q.levi.group.harishChandraPair}
  (hi : γ.IsInducingPrincipalSeriesDecomposition Q P δ ν W M)
include hi

namespace IsInducingPrincipalSeriesDecomposition

theorem central_differential {μ : VoganCompactType.{u,v,t} Q.levi.group} (ho : μ.OccursIn W)
    (X : (L).realKAlgebra) (hc : X.val ∈ center ℝ (L).lieAlgebra) :
    ∀ x, μ.compactDifferential X x = γ.leviScalar Q ((1 : ℂ) ⊗ₜ[ℝ] X.val) • x := by
  obtain ⟨h,hδ,_,π,_,_,_,_,_,hp,hW,_⟩ := hi
  obtain ⟨e⟩ := ParabolicPair.exists_characterEvaluation h.isMinimal (π := π) hp hW
  obtain ⟨f,hf⟩ := ho
  obtain ⟨v,hv,he⟩ := e.exists_eigenvector hδ hf
  have hn : v ≠ 0 := by rintro rfl; rw [map_zero,map_zero] at he; exact zero_ne_one he
  have hI := Q.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints)
  apply μ.central_scalar X hI hc hn
  apply μ.differential_of_exponential
  intro t
  let Y : γ.cartan.compactLie := ⟨_,h.central_mem_cartan X hc⟩
  let k := (L).maximalCompactOneParameter X.property t
  let s := γ.cartan.compactExp (t • Y)
  have hk : (k.val : G) = s.val := congrArg Subtype.val (Q.compactInclusion_oneParameter X t)
  have hk' : k.val ∈ P.zeroLeviSubgroup := by
    have hs : s.val ∈ P.zeroLeviSubgroup.map (R.complexLieNormalizer Q.lie).subtype := by
      rw [h.2.2.2.2.1]; exact s.property
    obtain ⟨m,hm,he'⟩ := hs
    exact (show m = k.val from Subtype.ext (he'.trans hk.symm)) ▸ hm
  obtain ⟨χ,hχ,_,_,hdiff⟩ := h.2.2.2.2.2.2.2.2.2
  have hv' := (P.mem_inducingCharacterSpace h.isMinimal δ μ).mp hv ⟨k.val,hk'⟩
  rw [hχ _ s hk,hdiff] at hv'
  rw [γ.leviScalar_eq h.1 X Y.property]
  exact hv'

theorem compact_scalar {μ : VoganCompactType.{u,v,t} Q.levi.group} (ho : μ.OccursIn W)
    (Y : (L).kAlgebra) (hy : Q.compactLieInclusion Y = Z) (x : μ.module.Space) :
    μ.module.lieAction Y x = γ.leviScalar Q Y.val • x := by
  obtain ⟨X,rfl⟩ := VoganThetaParabolic.imaginary_of_inclusion (X := γ.gradingGenerator) hy
  have he : (L).compactTmul Complex.I X = Complex.I • (L).compactTmul 1 X := by
    apply Subtype.ext
    change Complex.I ⊗ₜ[ℝ] X.val = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] X.val)
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [he,map_smul,LinearMap.smul_apply]
  change Complex.I • μ.compactDifferential X x =
    γ.leviScalar Q (Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] X.val)) • x
  rw [hi.central_differential ho X (hi.1.1.lift_central hy),map_smul,smul_eq_mul,mul_smul]

private theorem scalar_of_occurrences (V : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair)
    (hV : ∀ μ : VoganCompactType.{u,v,0} Q.levi.group, μ.OccursIn V → μ.OccursIn W) :
    γ.HasGradingScalar Q V := by
  intro Y hy x
  rw [← sub_eq_zero]
  by_contra hn
  obtain ⟨μ,e,he⟩ := VoganCompactType.exists_projection V _ hn
  have ho : μ.OccursIn W := by
    apply hV
    refine ⟨e.incl,fun h => he ?_⟩
    have h' := e.left_inv (e.proj (V.lieAction Y.val x - γ.leviScalar Q Y.val • x))
    rw [h] at h'
    exact h'.symm.trans (map_zero e.proj)
  apply he
  rw [map_sub,map_smul,μ.projection_lie V e.proj Y,hi.compact_scalar ho Y hy,sub_self]

theorem gradingScalar : γ.HasGradingScalar Q W := hi.scalar_of_occurrences W fun _ => id

theorem gradingScalar_piece (a : ι) : γ.HasGradingScalar Q (M a) := by
  apply hi.scalar_of_occurrences
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs⟩ := hi
  exact fun μ ho => (hs.occursIn_iff μ).mpr ⟨a,ho⟩

end IsInducingPrincipalSeriesDecomposition
end Langlands.RealReductive.VoganCharacterData
