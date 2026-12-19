import Langlands.Endoscopy.Truncation.PinnedEquivariance
import Langlands.Endoscopy.Truncation.PinnedConeProof
import Langlands.Endoscopy.Truncation.PinnedHeightProof
import Langlands.Endoscopy.Truncation.EquivarianceProof
import Langlands.Representation.Aubert.General.GeneralLinearRationalIndexing

/-! # The pinned comparison at the standard compact subgroup of GL: proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.GeneralLinear Global AdelicGroupPoints
  GeneralLinearStandardFamily Aubert.General.RationalPointFamily.GL
open TwistedAubert Aubert.ActualCutComplex

universe u

section Blocks

variable (F : Type u) [Field F] (n : ℕ)

local notation "𝔻" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))
local notation "GLG" => groupScheme (Fin n) (CommRingCat.of F)
local notation "iD" => diagonalTorus (Fin n) (CommRingCat.of F)
local notation "ν₀" => upperCocharacter F n

/-- Every set of simple roots of the upper chamber is the set of uncut adjacent
characters of the block shape with some set of cuts. -/
theorem exists_cuts_blockSimpleRoots {J : Set (characterLattice 𝔻)}
    (hJ : J ⊆ simpleRelativeRoots iD ν₀) :
    ∃ s : Cuts n, blockSimpleRoots F (shape s) = J := by
  classical
  refine ⟨(Finset.univ.filter fun a => simpleRootCharacter F a ∈ J)ᶜ, ?_⟩
  rw [simpleRelativeRoots_eq] at hJ
  ext χ
  simp only [blockSimpleRoots, Set.mem_image, Finset.mem_coe,
    Langlands.GeneralLinear.BlockShape.mem_uncuts_iff, shape,
    Langlands.GeneralLinear.BlockShape.cuts_cutEquiv_symm, Finset.mem_compl,
    Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hχ
    obtain ⟨a, rfl⟩ := hJ hχ
    exact ⟨a, hχ, rfl⟩

/-- The standard parabolic of the upper chamber for a block subset of simple roots is
the block parabolic. -/
theorem range_parabolicHom_blockSimpleRoots (B : Langlands.GeneralLinear.BlockShape n) :
    SubgroupFunctor.range (Standard.parabolicHom iD ν₀ (blockSimpleRoots F B)) =
      blockShapeParabolic B (CommRingCat.of F) := by
  rw [(Standard.isRepresentedBy_parabolicHom iD ν₀ _).2]
  exact standardParabolic_blockSimpleRoots F ν₀ (upperCocharacter_strictAnti F n) B

/-- The standard unipotent radical of the upper chamber for a block subset of simple
roots is the block unipotent radical. -/
theorem range_unipotentHom_blockSimpleRoots (B : Langlands.GeneralLinear.BlockShape n) :
    SubgroupFunctor.range (Standard.unipotentHom iD ν₀ (blockSimpleRoots F B)) =
      blockShapeUnipotent B (CommRingCat.of F) := by
  rw [(Standard.isRepresentedBy_unipotentHom iD ν₀ _).2]
  exact standardUnipotent_blockSimpleRoots F ν₀ (upperCocharacter_strictAnti F n) B

/-- An automorphism reversing the standard block subgroups matches the standard pair for
`J` with the standard pair for its negated reversal. -/
theorem matchesPair_reverseCharacter (e : GLG ≅ GLG) (he : ReversesBlocks e)
    {J : Set (characterLattice 𝔻)} (hJ : J ⊆ simpleRelativeRoots iD ν₀) :
    MatchesPair iD ν₀ e J (reverseCharacter F n '' J) := by
  obtain ⟨s, rfl⟩ := exists_cuts_blockSimpleRoots F n hJ
  rw [reverseCharacter_blockSimpleRoots]
  refine ⟨?_, ?_⟩
  · rw [range_parabolicHom_blockSimpleRoots, range_parabolicHom_blockSimpleRoots]
    exact he.parabolic s
  · rw [range_unipotentHom_blockSimpleRoots, range_unipotentHom_blockSimpleRoots]
    exact he.radical s

end Blocks

/-- The geometric comparison, given the height comparison for the pinned involution. -/
theorem pinnedCompatibility_of_height (hh : PinnedHeightStatement.{u}) :
    PinnedCompatibilityStatement.{u} := by
  intro F _ _ n e he hr D
  exact
    { simple := reverseCharacter_simpleRelativeRoots F n
      pairs := fun J hJ => matchesPair_reverseCharacter F n e hr hJ
      height_map := fun x => height_pinned_standard F n hh e he x
      cone := fun J hJ v => tauHat_reverseParameter F n pinnedCone D J hJ v }

/-- The operator comparison, given general equivariance and the geometric comparison. -/
theorem pinnedEquivariance_of (hE : EquivarianceStatement.{u})
    (hc : PinnedCompatibilityStatement.{u}) : PinnedEquivarianceStatement.{u} := by
  intro F _ _ n e he hr D
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  exact (hE (isConnectedReductive_generalLinear F (Fin n))
    (isMaximalSplitTorus_diagonalTorus F) (upperCocharacter_generic F n) D
    (isIwasawaCompact_upper F n) (bijective_restrictToTorus_upper F n)).1 e
    (reverseCharacter F n) (reverseParameter F n) (hc F n e he hr D)

/-- Both comparisons, given general equivariance and the height comparison. -/
theorem pinnedTransport_of (hE : EquivarianceStatement.{u}) (hh : PinnedHeightStatement.{u}) :
    PinnedTransportStatement.{u} :=
  ⟨pinnedCompatibility_of_height hh, pinnedEquivariance_of hE (pinnedCompatibility_of_height hh)⟩

/-- The geometric matching of standard parabolics and the operator comparison for every
pinned involution reversing the standard blocks. -/
theorem pinnedTransport : PinnedTransportStatement.{u} :=
  pinnedTransport_of equivariance pinnedHeight

end Langlands.Endoscopy.Truncation
