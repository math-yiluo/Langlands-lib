import Langlands.Representation.RealReductive.VoganCharacterOccurrence
import Langlands.Representation.RealReductive.VoganUnitaryShift
import Langlands.Representation.RealReductive.VoganPrincipalFamily
import Langlands.Representation.RealReductive.FullLeviRefinement
import Langlands.Representation.Archimedean.HilbertIntertwinerEvaluation

/-! # Reduction of fine compact coverage to irreducible unitary constituents -/

set_option autoImplicit false
noncomputable section
namespace Langlands.RealReductive
open Langlands.Archimedean HarishChandraPair
universe u v w z i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace HilbertRepresentation
variable {π : HilbertRepresentation.{v,w} G} {τ : HilbertRepresentation.{v,z} G}

omit [IsTopologicalGroup G] in
/-- A nonzero unitary subrepresentation receives a bounded injective map
from some irreducible summand of any finite orthogonal decomposition. -/
theorem IsOrthogonalSumOf.exists_injection {ι : Type i} [Fintype ι]
    {parts : ι → HilbertRepresentation.{v,w} G} (hs : π.IsOrthogonalSumOf parts)
    (hu : π.IsUnitary) (I : τ.Space →ₗᵢ[ℂ] π.Space) (hn : Nontrivial τ.Space)
    (hI : ∀ g x, I (τ.action g x) = π.action g (I x)) :
    ∃ (a : ι) (T : (parts a).Space →L[ℂ] τ.Space), Function.Injective T ∧
      ∀ g x, T ((parts a).action g x) = τ.action g (T x) := by
  obtain ⟨j,hj,_,hsum⟩ := hs
  have ht : τ.IsUnitary := by
    intro g x y
    rw [← I.inner_map_map,hI,hI,hu,I.inner_map_map]
  let p := I.toContinuousLinearMap.adjoint
  have hp : ∀ g x, p (π.action g x) = τ.action g (p x) :=
    adjoint_mem_boundedIntertwiners τ.action π.action ht hu ⟨I.toContinuousLinearMap,hI⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : τ.Space)
  obtain ⟨y,hy⟩ := hsum (I x)
  change ∑ a, j a (y a) = I x at hy
  have he : ∑ a, p (j a (y a)) = x := by
    rw [← map_sum,hy]
    exact DFunLike.congr_fun I.adjoint_comp_self x
  obtain ⟨a,ha⟩ : ∃ a, p (j a (y a)) ≠ 0 := by
    by_contra! h
    exact hx (he.symm.trans (Finset.sum_eq_zero fun a _ => h a))
  let T := p.comp (j a).toContinuousLinearMap
  have hT (g : G) (v : (parts a).Space) : T ((parts a).action g v) = τ.action g (T v) := by
    change p (j a _) = _
    rw [(hj a).2,hp]
    rfl
  refine ⟨a,T,?_,hT⟩
  change Function.Injective T.toLinearMap
  apply LinearMap.ker_eq_bot.mp
  refine ((hj a).1.2 T.ker T.isClosed_ker ?_).resolve_right ?_
  · intro g v hv
    change T ((parts a).action g v) = 0
    rw [hT,show T v = 0 from hv,map_zero]
  · intro hk
    exact ha (show y a ∈ T.ker by rw [hk]; exact Submodule.mem_top)

end HilbertRepresentation

/-- An injective bounded intertwiner transports compact types of the canonical
pair modules without an admissibility assumption. -/
theorem VoganCompactType.OccursIn.of_hilbert_injection {π : HilbertRepresentation.{v,w} G}
    {τ : HilbertRepresentation.{v,z} G} {μ : VoganCompactType.{u,v,i} R}
    (ho : μ.OccursIn (hilbertPairModule R π)) (T : π.Space →L[ℂ] τ.Space)
    (hi : Function.Injective T) (hT : ∀ g x, T (π.action g x) = τ.action g (T x)) :
    μ.OccursIn (hilbertPairModule R τ) := by
  let t := harishChandraSpaceMap R (π₁ := π) (π₂ := τ) T hT
  have ht := harishChandraSpaceMap_injective R (π₁ := π) (π₂ := τ) T hT hi
  obtain ⟨f,hf⟩ := ho
  have hg (k : R.maximalCompact) (x : μ.module.Space) :
      t (f (μ.module.groupAction k x)) = (hilbertPairModule R τ).groupAction k (t (f x)) := by
    rw [f.isIntertwining]
    exact Subtype.ext (hT k (f x).val)
  let g := (t.comp f.toLinearMap).intertwiningMap_of_isIntertwiningMap μ.module.groupAction
    (hilbertPairModule R τ).groupAction hg
  refine ⟨g,fun hz => hf ?_⟩
  ext x
  apply ht
  exact (show t (f x) = 0 from DFunLike.congr_fun hz x).trans (map_zero t).symm

namespace VoganCharacterData.HasThetaStableData
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} (h : γ.HasThetaStableData Q P δ ν)
local notation "L" => Q.levi.group
local notation "χ₀" => HilbertRepresentation.ofCharacter δ h.continuous_character

/-- The unitary series defined by the same character and the imaginary part
of the parameter, realized on the original character line. -/
def imaginarySeries : HilbertRepresentation.{v,v} (R.complexLieNormalizer Q.lie) :=
  P.normalizedInduction (χ₀) (P.imaginaryProjection ν)

theorem imaginarySeries_unitary : h.imaginarySeries.IsUnitary := by
  let := P.compactSpace_zeroLeviSubgroup h.isMinimal
  exact P.isUnitary_normalizedInduction _ _
    (Q.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints))
    (HilbertRepresentation.isUnitary_ofCharacter δ h.continuous_character) (P.imaginaryProjection_re ν)

theorem imaginarySeries_decomposition :
    ∃ (n : ℕ) (parts : Fin n → HilbertRepresentation.{v,v} (R.complexLieNormalizer Q.lie)),
      h.imaginarySeries.IsOrthogonalSumOf parts := by
  let := P.compactSpace_zeroLeviSubgroup h.isMinimal
  exact P.exists_isOrthogonalSumOf_normalizedInduction _ _
    (Q.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints))
    (HilbertRepresentation.isIrreducible_ofCharacter δ h.continuous_character)
    (HilbertRepresentation.isUnitary_ofCharacter δ h.continuous_character) (P.imaginaryProjection_re ν)

set_option maxHeartbeats 1000000 in
/-- It suffices to find a fine compact type in each irreducible constituent of
one orthogonal decomposition at the imaginary projection of the parameter. -/
theorem covered_principalFamily {n : ℕ}
    {parts : Fin n → HilbertRepresentation.{v,v} (R.complexLieNormalizer Q.lie)}
    (hs : h.imaginarySeries.IsOrthogonalSumOf parts)
    (hc : ∀ b, ∃ μ : VoganCompactType.{u,v,0} L, γ.IsFineCompactType Q P δ ν μ ∧
      μ.OccursIn (hilbertPairModule L (parts b))) :
    ∃ F : PrincipalFamily.{u,v,w} h, ∀ a, ∃ μ : VoganCompactType.{u,v,0} L,
      γ.IsFineCompactLabel Q P δ ν μ ∧ μ.OccursIn (F.inducing a) := by
  have hQ := Q.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints)
  have hi : (liftedCharacter.{u,v,w} h).IsIrreducible := HilbertRepresentation.IsIrreducible.of_linearIsometryEquiv
    (characterEquiv.{u,v,w} h) (characterEquiv_action.{u,v,w} h) (HilbertRepresentation.isIrreducible_ofCharacter _ _)
  have hu : (liftedCharacter.{u,v,w} h).IsUnitary := by
    let := P.compactSpace_zeroLeviSubgroup h.isMinimal
    intro m x y
    obtain ⟨x,rfl⟩ := (characterEquiv.{u,v,w} h).surjective x
    obtain ⟨y,rfl⟩ := (characterEquiv.{u,v,w} h).surjective y
    rw [← characterEquiv_action,← characterEquiv_action,(characterEquiv.{u,v,w} h).inner_map_map,(characterEquiv.{u,v,w} h).inner_map_map]
    exact HilbertRepresentation.isUnitary_ofCharacter _ _ m x y
  obtain ⟨hIunit,r,pieces,hpieces⟩ :=
    P.unitaryStageOfNonpositive_decomposition ν h.nonpositive (liftedCharacter.{u,v,w} h) hQ hi hu
  let Z := fun a => hilbertPairModule L ((P.unitaryStageOfNonpositive ν h.nonpositive).outerSeries (pieces a))
  let c := (characterEquiv.{u,v,w} h).symm
  have hc' (m : P.zeroLeviSubgroup) (x : (liftedCharacter.{u,v,w} h).Space) :
      c ((liftedCharacter.{u,v,w} h).action m x) = (χ₀).action m (c x) := by
    apply (characterEquiv.{u,v,w} h).injective
    dsimp only [c]
    rw [(characterEquiv.{u,v,w} h).apply_symm_apply,characterEquiv_action,(characterEquiv.{u,v,w} h).apply_symm_apply]
  have hiZ : γ.IsInducingPrincipalSeriesDecomposition Q P δ ν (principalModule.{u,v,w} h) Z :=
    ⟨h,h.continuous_character,P.isStagedInductionDecomposition_of_orthogonal ν
      h.nonpositive (δ := χ₀) (σ := liftedCharacter.{u,v,w} h) c hc' pieces hIunit hpieces⟩
  have hsum : IsPairModuleDirectSum (principalModule.{u,v,w} h) Z := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hsum⟩ := hiZ
    exact hsum
  obtain ⟨X,Y,hx,hy,hs'⟩ := VoganThetaParabolic.exists_standard_directSum (Q := Q) hsum
  refine ⟨⟨r,Z,X,Y,hiZ,hx,hy,hs'⟩,?_⟩
  intro a
  obtain ⟨τ,I,hn,hI,ht⟩ := P.exists_imaginary_piece (liftedCharacter.{u,v,w} h) ν h.nonpositive hIunit hpieces a
  let e := P.normalizedInductionCoeffEquiv (P.imaginaryProjection ν) (τ := χ₀)
    (σ := liftedCharacter.{u,v,w} h) c hc'
  let J : τ.Space →ₗᵢ[ℂ] h.imaginarySeries.Space := e.toLinearIsometry.comp I
  have hJ (g : R.complexLieNormalizer Q.lie) (x : τ.Space) :
      J (τ.action g x) = h.imaginarySeries.action g (J x) :=
    (congrArg e (hI g x)).trans (P.normalizedInductionCoeffEquiv_intertwines (P.imaginaryProjection ν)
      (τ := χ₀) (σ := liftedCharacter.{u,v,w} h) c hc' g (I x))
  obtain ⟨b,T,hiT,hT⟩ := hs.exists_injection h.imaginarySeries_unitary (τ := τ) J hn hJ
  obtain ⟨μ,hm,ho⟩ := hc b
  have ho' := ht μ (ho.of_hilbert_injection (τ := τ) T hiT hT)
  exact ⟨μ,hm.label_of_piece hiZ (a := a) ho',ho'⟩

end VoganCharacterData.HasThetaStableData
end Langlands.RealReductive
