import Langlands.Representation.RealReductive.VoganMixedInput
import Langlands.Representation.RealReductive.VoganThetaLeviInnerType
import Langlands.Representation.RealReductive.FiniteDimensionalTensorCharacter

/-! # The character line for direct derived induction -/

noncomputable section
namespace Langlands.RealReductive.VoganCharacterData.HasThetaStableData
open Langlands.Archimedean.HarishChandraPair
open private uliftInnerProductSpace from
  Langlands.Representation.RealReductive.HilbertRepresentationTransport
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} (h : γ.HasThetaStableData Q P δ ν)

local notation "χ₀" => HilbertRepresentation.ofCharacter δ h.continuous_character

/-- Realize the character on a line in the universe of the inducing modules. -/
def liftedCharacter : HilbertRepresentation.{v,max u v w} P.zeroLeviSubgroup := by
  let := uliftInnerProductSpace.{0,max u v w} (χ₀).Space
  let L : (χ₀).Space ≃ₗᵢ[ℂ] ULift.{max u v w} (χ₀).Space :=
    (LinearIsometryEquiv.ulift ℂ (χ₀).Space).symm
  exact (χ₀).transport L

def characterEquiv : (χ₀).Space ≃ₗᵢ[ℂ] (liftedCharacter.{u,v,w} h).Space := by
  let := uliftInnerProductSpace.{0,max u v w} (χ₀).Space
  let L : (χ₀).Space ≃ₗᵢ[ℂ] ULift.{max u v w} (χ₀).Space :=
    (LinearIsometryEquiv.ulift ℂ (χ₀).Space).symm
  exact (χ₀).transportEquiv L


theorem characterEquiv_action (m : P.zeroLeviSubgroup) (x : (χ₀).Space) :
    (characterEquiv.{u,v,w} h) ((χ₀).action m x) = (liftedCharacter.{u,v,w} h).action m ((characterEquiv.{u,v,w} h) x) := by
  let := uliftInnerProductSpace.{0,max u v w} (χ₀).Space
  let L : (χ₀).Space ≃ₗᵢ[ℂ] ULift.{max u v w} (χ₀).Space :=
    (LinearIsometryEquiv.ulift ℂ (χ₀).Space).symm
  exact (χ₀).transportEquiv_intertwines L m x

theorem liftedCharacter_action (m : P.zeroLeviSubgroup) (x : (liftedCharacter.{u,v,w} h).Space) :
    (liftedCharacter.{u,v,w} h).action m x = (δ m : ℂ) • x := by
  obtain ⟨x,rfl⟩ := (characterEquiv.{u,v,w} h).surjective x
  rw [← characterEquiv_action,← map_smul]
  rfl

local instance : FiniteDimensional ℂ (liftedCharacter.{u,v,w} h).Space := by
  let : FiniteDimensional ℂ (χ₀).Space := inferInstanceAs (FiniteDimensional ℂ ℂ)
  exact Module.Finite.equiv (characterEquiv.{u,v,w} h).toLinearEquiv

theorem liftedCharacter_admissible : IsAdmissibleLC (liftedCharacter.{u,v,w} h).action P.zeroLevi.maximalCompact := by
  intro d M _
  infer_instance

/-- The full inducing principal series on canonical Harish-Chandra vectors. -/
def principalModule : ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair :=
  hilbertPairModule Q.levi.group (P.normalizedInduction (liftedCharacter.{u,v,w} h) ν)

/-- The normalized coefficient with the theta-stable determinant twist. -/
def principalLine : ModuleRep.{v,u,max u v w} (Q.mixedPair P) :=
  Q.mixedInput P (P.realParabolicCoefficient (hilbertPairModule P.zeroLevi (liftedCharacter.{u,v,w} h)) ν)


/-- All vectors of the inducing line are smooth and compact finite. -/
def principalLineEquiv : (principalLine.{u,v,w} h).Space ≃ₗ[ℂ] ℂ := by
  let f : (principalLine.{u,v,w} h).Space →ₗ[ℂ] (liftedCharacter.{u,v,w} h).Space := (harishChandraSpace P.zeroLevi (liftedCharacter.{u,v,w} h).toFrechet).subtype
  have hf : Function.Bijective f := by
    refine ⟨Subtype.val_injective, fun x => ⟨⟨x,?_⟩,rfl⟩⟩
    rw [P.zeroLevi.harishChandraSpace_eq_top_of_finiteDimensional (liftedCharacter.{u,v,w} h)]
    exact Submodule.mem_top
  exact (LinearEquiv.ofBijective f hf).trans (characterEquiv.{u,v,w} h).symm.toLinearEquiv

theorem principalLine_finrank : Module.finrank ℂ (principalLine.{u,v,w} h).Space = 1 :=
  (principalLineEquiv.{u,v,w} h).finrank_eq.trans (Module.finrank_self ℂ)

theorem standard_principal_iff (X : ModuleRep.{v,u,z} R.harishChandraPair) :
    Q.IsStandardInduction (principalModule.{u,v,w} h) X ↔ IsDerivedRightAdjointValue (Q.mixedMap P) Q.degree (principalLine.{u,v,w} h) X :=
  VoganThetaParabolic.standard_normalized_iff.{u,v,w,z} Q P (liftedCharacter.{u,v,w} h) ν
    (liftedCharacter_admissible.{u,v,w} h) X

/-- The canonical principal module admits the required inducing decomposition. -/
theorem principal_decomposition :
    ∃ (n : ℕ) (pieces : Fin n → ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair),
      γ.IsInducingPrincipalSeriesDecomposition Q P δ ν (principalModule.{u,v,w} h) pieces := by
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
  obtain ⟨hI,n,pieces,hpieces⟩ :=
    P.unitaryStageOfNonpositive_decomposition ν h.nonpositive (liftedCharacter.{u,v,w} h) hQ hi hu
  refine ⟨n,_,h,h.continuous_character,P.isStagedInductionDecomposition_of_orthogonal ν
    h.nonpositive (δ := χ₀) (σ := liftedCharacter.{u,v,w} h) (characterEquiv.{u,v,w} h).symm ?_ pieces hI hpieces⟩
  intro m x
  apply (characterEquiv.{u,v,w} h).injective
  rw [(characterEquiv.{u,v,w} h).apply_symm_apply,characterEquiv_action,(characterEquiv.{u,v,w} h).apply_symm_apply]

end Langlands.RealReductive.VoganCharacterData.HasThetaStableData
