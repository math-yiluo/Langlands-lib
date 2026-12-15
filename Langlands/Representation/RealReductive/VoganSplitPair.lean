import Langlands.Representation.RealReductive.VoganSplitCentralizer
import Langlands.Representation.RealReductive.VoganThetaLeviInnerType
import Langlands.Representation.RealReductive.MinimalParabolicPairExistence
import Langlands.Representation.RealReductive.LeviInnerType
import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.InnerTypeLieCenterProof

/-! # A minimal parabolic in the theta-stable Levi and its compact factor -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive.VoganCharacterData

open RealReductiveGroup
universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (γ : VoganCharacterData R)
local notation "L" => γ.thetaParabolic.levi.group
local notation "𝔞" => γ.cartan.ambientSplitLie

open private exists_regular_in_splitSubmodule from
  Langlands.Representation.RealReductive.MinimalParabolicPairExistence

/-- The split part of the given Cartan is the split component of a parabolic pair in the Levi. -/
theorem exists_splitPair : ∃ P : ParabolicPair (L), P.splitPart = 𝔞 := by
  have hle : 𝔞 ≤ (L).lieAlgebra.toSubmodule := by
    rintro _ ⟨X,hX,rfl⟩
    exact γ.cartan_mem_levi γ.thetaParabolic_hasRootGeometry X hX.1
  have hd : ∀ X ∈ 𝔞, (L).dagger X = X := by
    rintro _ ⟨X,hX,rfl⟩
    rw [γ.thetaParabolic.levi.dagger_eq]
    exact R.mem_pSpace.mp hX.2
  have hc : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, X * Y = Y * X := by
    rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩
    exact (γ.cartan.commute X hX.1 Y hY.1).eq
  obtain ⟨H,hH,hr⟩ := exists_regular_in_splitSubmodule (L) 𝔞 hd hc
  exact ⟨{ splitPart := 𝔞
           splitPart_le := hle
           dagger_eq := hd
           commute := hc
           mem_splitPart := fun X hX hfix hcenter =>
             γ.split_maximal ⟨X,hX⟩ ((L).mem_pSpace.mpr hfix) fun Y hY =>
               hcenter Y (hle hY) (fun Z hZ => hc Z hZ Y hY)
           regular := H
           regular_mem := hH
           regular_spec := fun Y _ hY => hr Y hY }, rfl⟩

/-- An initial minimal pair before imposing any chamber condition on the split exponent. -/
def initialPair : ParabolicPair (L) := γ.exists_splitPair.choose

theorem initialPair_splitPart : γ.initialPair.splitPart = 𝔞 := γ.exists_splitPair.choose_spec

theorem splitPair_minimal (P : ParabolicPair (L)) (hp : P.splitPart = 𝔞) : P.IsMinimal := by
  intro X hX hd hc
  rw [hp] at hc ⊢
  exact γ.split_maximal ⟨X,hX⟩ ((L).mem_pSpace.mpr hd) fun H hH => (hc H hH).symm

/-- The Levi Lie algebra of this minimal pair is the original real Cartan. -/
theorem splitPair_centralizer (P : ParabolicPair (L)) (hp : P.splitPart = 𝔞) (X : A) : X ∈ P.leviGroup.lieAlgebra ↔
    ∃ Y ∈ γ.cartan.lie, (Y : A) = X := by
  rw [P.mem_lieAlgebra_leviGroup, hp]
  constructor
  · rintro ⟨hX,hc⟩
    exact ⟨_, γ.mem_cartan_of_commute_split ⟨X,hX⟩ fun H hH => (hc H hH).symm, rfl⟩
  · rintro ⟨Y,hY,rfl⟩
    refine ⟨γ.cartan_mem_levi γ.thetaParabolic_hasRootGeometry Y hY, ?_⟩
    rintro _ ⟨Z,hZ,rfl⟩
    exact γ.cartan.commute Z hZ.1 Y hY

/-- Inner type rules out a nontrivial action of the component group on the abelian Levi. -/
theorem splitPair_fixes_cartan (P : ParabolicPair (L)) (hp : P.splitPart = 𝔞) (g : P.leviSubgroup) (X : R.lieAlgebra) (hX : X ∈ γ.cartan.lie) :
    R.adjoint (g.1 : G) X = X := by
  have hi := P.leviGroup_isInnerType adjointTorusCentralizerStatement
    (γ.thetaParabolic.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints))
  let Y : P.leviGroup.lieAlgebra := ⟨X, (γ.splitPair_centralizer P hp X).mpr ⟨X,hX,rfl⟩⟩
  have hz : Y ∈ LieAlgebra.center ℝ P.leviGroup.lieAlgebra := by
    apply (LieModule.mem_maxTrivSubmodule ℝ _ _ _).mpr
    intro Z
    obtain ⟨T,hT,he⟩ := (γ.splitPair_centralizer P hp Z).mp Z.2
    apply Subtype.ext
    change (Z : A) * (X : A) - (X : A) * (Z : A) = 0
    rw [← he, (γ.cartan.commute T hT X hX).eq, sub_self]
  have he := (P.leviGroup.adjoint_eq_self_iff_commute g Y).mp
    (innerTypeLieCenter A _ P.leviGroup hi g Y hz)
  rw [P.leviGroup_toUnits_apply, γ.thetaParabolic.levi.toUnits_eq] at he
  exact (R.adjoint_eq_self_iff_commute _ _).mpr he

/-- The zero Levi in the minimal pair maps onto the full compact Cartan factor. -/
theorem splitPair_zeroLevi (P : ParabolicPair (L)) (hp : P.splitPart = 𝔞) : P.zeroLeviSubgroup.map
    (R.complexLieNormalizer γ.thetaParabolic.lie).subtype = γ.cartan.compactSubgroup := by
  rw [P.zeroLeviSubgroup_eq_leviSubgroup_inf_maximalCompact (γ.splitPair_minimal P hp)]
  ext g
  constructor
  · rintro ⟨s,⟨hs,hk⟩,rfl⟩
    exact ⟨γ.splitPair_fixes_cartan P hp ⟨s,hs⟩, (γ.thetaParabolic.levi.mem_maximalCompact s).mp hk⟩
  · rintro ⟨hg,hk⟩
    have hn : R.complexLieNormalizer γ.thetaParabolic.lie =
        R.compactGeneratorCentralizer γ.gradingGenerator :=
      R.compactGrading_normalizer_eq γ.gradingGenerator
        (connectedRealPointsInnerType A G R γ.connectedRealPoints) γ.grading_span
    have hmem : g ∈ R.complexLieNormalizer γ.thetaParabolic.lie := by
      rw [hn, R.mem_compactGeneratorCentralizer]
      exact (R.adjoint_eq_self_iff_commute g γ.compactPoint).mp (hg _ γ.compactPoint.2)
    let s : R.complexLieNormalizer γ.thetaParabolic.lie := ⟨g,hmem⟩
    refine ⟨s,⟨?_,(γ.thetaParabolic.levi.mem_maximalCompact s).mpr hk⟩,rfl⟩
    apply P.toUnits_mem_leviUnits_iff.mp
    rw [P.mem_leviUnits, hp]
    refine ⟨⟨s,rfl⟩,?_⟩
    rintro _ ⟨X,hX,rfl⟩
    rw [γ.thetaParabolic.levi.toUnits_eq]
    exact (R.adjoint_eq_self_iff_commute g X).mp (hg X hX.1)

end Langlands.RealReductive.VoganCharacterData
