import Langlands.Representation.RealReductive.CayleyWallDiscreteTranslation
import Langlands.Representation.RealReductive.FiniteIndexComponentModel

/-! # Extending the translated connected limit across the wall sign -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i j t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace GKModule
variable {I : Type t} [Group I] [Fintype I] {p : R.maximalCompact →* I} {s : I → R.maximalCompact}
  {X : GKModule.{u,v,w} R} {Y : GKModule.{u,v,i} R.identityComponent}
local notation "D" => R.identityComponent
local notation "H" => Subgroup.connectedComponentOfOne G

/-- If a compact element belongs to the connected group, its scalar on the
full module also acts on a Hilbert model of the identity coset. -/
theorem CosetFiber.scalar_on_component (C : X.CosetFiber Y p s)
    {σ : HilbertRepresentation.{v,j} H} {c : R.maximalCompact} {a : ℂ}
    (hx : X.HasCompactScalar c a) (he : Y.IsEquivalent (hilbertGKModule (D) σ))
    (hc : (c : G) ∈ H) : ∀ x, σ.action ⟨c,hc⟩ x = a • x := by
  let k : (D).maximalCompact := ⟨⟨c,hc⟩,(R.mem_identityComponent_maximalCompact_iff _).mpr c.property⟩
  have hk : R.identityCompactInclusion k = c := Subtype.ext rfl
  have hy (y : Y.Space) : Y.compactAction k y = a • y := by
    have h := C.incl_compact k y
    rw [hk,hx,← map_smul] at h
    exact (Function.LeftInverse.injective (show Function.LeftInverse C.proj C.incl from C.left_inv)) h
  obtain ⟨e,he⟩ := he
  have hk' (x : (hilbertGKModule (D) σ).Space) :
      (hilbertGKModule (D) σ).compactAction k x = a • x := by
    obtain ⟨y,rfl⟩ := e.surjective x
    exact (he.1 k y).symm.trans ((congrArg e (hy y)).trans (map_smul e a y))
  have h : Set.EqOn (σ.action ⟨c,hc⟩ : σ.Space → σ.Space)
      (fun x : σ.Space => a • x) (harishChandraSpace (D) σ.toFrechet : Set σ.toFrechet.Space) :=
    fun x h => congrArg Subtype.val (hk' ⟨x,h⟩)
  exact congrFun (Continuous.ext_on (dense_harishChandraSpace (D) σ.toFrechet)
    (σ.action ⟨c,hc⟩).continuous (continuous_const.smul continuous_id) h)
end GKModule

namespace RealReductiveGroup.RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)} {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "M" => Q.zeroLeviSubgroup
local notation "U" => C.wallLeviExtension hh ht Q hQ
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "D" => Q.zeroLevi.identityComponent
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "t₁" => Q.zeroLevi.identityComponentCartanSubalgebra B
local notation "L" => C.wallLeviConnectedParameter hh Q hQ
local notation "Γ" => C.wallLeviConnectedPositiveRoots hh Q hQ S
local notation "hU" => C.connectedComponent_le_wallLeviExtension hh ht Q hQ
local notation "c" => C.compactWallLeviSign hh ht Q hQ
local notation "a₀" => wallResidualSign S β lam

/-- Induce a unitary irreducible connected limit extended by the prescribed wall sign. -/
def IsWallLeviLimit [Fintype (M ⧸ U)] (S : Finset (T →ₗ[ℝ] ℂ)) (lam : T →ₗ[ℝ] ℂ)
    (δ : HilbertRepresentation.{v,w} M) : Prop :=
  ∃ σ : HilbertRepresentation.{v,w} H, σ.IsIrreducible ∧ σ.IsUnitary ∧
    (D).IsLimitOfDiscreteSeries t₁ (L lam) (C.wallLeviConnectedPositiveRoots hh Q hQ S) σ ∧
    ∃ π : U →* (σ.Space →L[ℂ] σ.Space), (∀ x : H, π (Subgroup.inclusion hU x) = σ.action x) ∧
      (∀ v, π (C.wallLeviExtensionSign hh ht Q hQ) v = wallResidualSign S β lam • v) ∧
      ∃ e : δ.Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : M ⧸ U => σ.Space),
        ∀ (m : M) v, e (δ.action m v) = finiteIndexInducedAction U π m (e v)

variable [qF : Fintype (Q.zeroLeviSubgroup ⧸ C.wallLeviExtension hh ht Q hQ)]
set_option maxHeartbeats 2000000

/-- Recover the whole module from a connected limit and the scalar on the
compact coroot sign, retaining its exact infinitesimal character. -/
theorem exists_wallLeviLimit_of_cosetFiber
    {X : GKModule.{u,v,i} Q.zeroLevi} {Y : GKModule.{u,v,j} (D)}
    (B₀ : X.CosetFiber Y (Q.zeroLevi.compactQuotientMap U) (Q.zeroLevi.compactQuotientSection hU))
    (hM : Q.zeroLevi.IsInnerType) (hsign : X.HasCompactScalar c a₀) (ha₂ : a₀ ^ 2 = 1)
    {σ : HilbertRepresentation.{v,w} H} (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
    (hl : (D).IsLimitOfDiscreteSeries t₁ (L lam) Γ σ)
    (heq : Y.IsEquivalent (hilbertGKModule (D) σ))
    (hχ : HasSpecifiedInfinitesimalCharacter (D) (harishChandraLieAction (D) σ.toFrechet)
      (C.connectedWallLeviCharacter hh Q hQ lam)) :
    ∃ δ : HilbertRepresentation.{v,w} M, C.IsWallLeviLimit hh ht Q hQ S lam δ ∧ δ.IsUnitary ∧
      IsAdmissibleLC δ.action Q.zeroLevi.maximalCompact ∧
      HasInfinitesimalCharacterOnHarishChandraModule Q.zeroLevi δ.toFrechet
        (C.wallLeviParameterCharacter hh Q hQ lam) ∧ X.IsEquivalent (hilbertGKModule Q.zeroLevi δ) := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hc := B₀.scalar_on_component hsign heq
  let δ := C.wallLeviRepresentation hh ht Q hQ σ ha₂ hc
  have hu' : δ.IsUnitary := by
    let : (H ⊔ Subgroup.zpowers (C.wallLeviSign hh ht Q hQ) : Subgroup M).Normal :=
      C.wallLeviExtension_normal hh ht Q hQ
    let : Fintype (M ⧸ (H ⊔ Subgroup.zpowers (C.wallLeviSign hh ht Q hQ) : Subgroup M)) := qF
    exact HilbertRepresentation.centralInvolutionInduction_unitary H σ (C.wallLeviSign_mem_center hh ht Q hQ)
      (C.wallLeviSign_sq hh ht Q hQ) ha₂ hc Q.zeroLevi.isOpen_connectedComponentOfOne hu
  obtain ⟨π,hπ,hcπ,e,he⟩ := C.wallLeviRepresentation_model hh ht Q hQ σ ha₂ hc
  have hs := (D).isAdmissible_of_isIrreducible_isUnitary σ hi hu
  have hm : IsFiniteIndexComponentModel hU σ δ := ⟨π,hπ,e,he⟩
  have ha := hm.admissible Q.zeroLevi hs
  obtain ⟨B₁,_⟩ := Q.zeroLevi.exists_cosetFiber_finiteIndex hU σ δ hs ha π hπ e he
  refine ⟨δ,⟨σ,hi,hu,hl,π,hπ,hcπ,e,he⟩,hu',ha,?_,?_⟩
  · rw [C.wallLeviParameterCharacter_pullback hh Q hQ]
    exact ⟨_,_,isHarishChandraModuleOf_harishChandra Q.zeroLevi δ.toFrechet,
      B₁.hasSpecifiedInfinitesimalCharacter hM hχ⟩
  · have hsign' : (hilbertGKModule Q.zeroLevi δ).HasCompactScalar c a₀ := fun x =>
      Subtype.ext (C.wallLeviSign_action_of_induced hh ht Q hQ (δ := δ) π hcπ e he x.val)
    exact B₀.isEquivalent_of_involution B₁ («c» := c) rfl (C.wallLeviSign_sq hh ht Q hQ)
      (C.wallLeviSign_mem_center hh ht Q hQ) hsign hsign' heq

local notation "Δ" => ((insert β S : Finset _) : Set (T →ₗ[ℝ] ℂ))
local notation "μ" => simpleWallShift Δ β
variable [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G] {m : Measure Q.zeroLevi.zeroGroup}
  {F : HilbertRepresentation.{v,max u v w} G}
  {δ : HilbertRepresentation.{v,max u v w} Q.zeroLeviSubgroup}

set_option maxHeartbeats 2600000 in
/-- Translation of a discrete wall coefficient to a nondegenerate connected
parameter gives an admissible unitary induction of a connected limit. -/
theorem exists_translatedWallLeviLimit (hα : R.IsRealCartanRoot h α)
    (hΔ : R.IsPositiveSystem T Δ) (hs : IsSimpleRoot Δ β)
    (hd : R.IsDominant T Δ lam) (hz : R.rootPairing T lam β = 0)
    (hi : R.IsAnalyticallyIntegral T (lam - rho Δ))
    (hn : (D).IsNondegenerateParameter t₁ (L lam) Γ)
    (hF : R.IsHilbertBottomFactor Δ (-μ) F) (hM : Q.zeroLevi.IsInnerType)
    (hw : C.IsWallLeviSeries hh ht Q hQ m S β (lam + μ) δ)
    (hδ : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) :
    ∃ τ : HilbertRepresentation.{v,max u v w} M, C.IsWallLeviLimit hh ht Q hQ S lam τ ∧
      τ.IsUnitary ∧ IsAdmissibleLC τ.action Q.zeroLevi.maximalCompact ∧
      C.IsWallCoefficientTranslation hh Q hQ lam μ F δ τ hM := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : FiniteDimensional ℂ F.Space := hF.1
  obtain ⟨σ,hσ,⟨B₀⟩⟩ := C.exists_translatedWallFiber hh ht Q hQ (lam := lam) (ξ := μ) F hM hδ.2.1 hw
  obtain ⟨π,hπ,he⟩ := C.exists_limit_connectedWallCoefficientBlock hh hα ht Q hQ hΔ hs hd hz hi hF hM hσ
  let := (D).locallyCompactSpace_zeroGroup
  obtain ⟨ρ,hir,hu,_,he'⟩ := connectedLimitInductionReduction
    connectedNondegenerateLimitIrreducible connectedIrreducibleLimitCoefficients
    connectedBifiniteDiscreteSeriesInduction A H (D) Measure.haar t₁ (L lam) Γ π hπ hn
  have hρ := (D).isLimitOfDiscreteSeries_of_hilbertGKModule_equivalent hπ he'
  have hχ : HasSpecifiedInfinitesimalCharacter (D) (harishChandraLieAction (D) ρ.toFrechet)
      (C.connectedWallLeviCharacter hh Q hQ lam) := by
    apply (D).hasSpecifiedInfinitesimalCharacter_of_equivalent_block
      (Bridge.isInnerType_identityComponent _ hM) hir ((D).isAdmissible_of_isIrreducible_isUnitary ρ hir hu)
      (X := (hilbertGKModule (D) σ).tensor (Q.splitWeightFactor F 0).restrictComponent)
    exact he.trans he'
  have ha₂ : a₀ ^ 2 = 1 :=
    wallResidualSign_sq R.isInnerType_of_connectedSpace ht hΔ ⟨Δ,hΔ,hd,hi⟩
  have hsign := C.wallCoefficientBlock_sign hh ht Q hQ (lam := lam) hΔ hs F hM hw hδ.2.1
  obtain ⟨τ,hτ,hu',ha,hχ',heq⟩ := C.exists_wallLeviLimit_of_cosetFiber hh ht Q hQ B₀ hM hsign ha₂
    hir hu hρ (he.trans he') hχ
  exact ⟨τ,hτ,hu',ha,C.wallLeviSeries_infinitesimalCharacter hh ht Q hQ hM hδ hw,hχ',heq⟩

attribute [local irreducible] ParabolicPair.normalizedInduction
set_option maxHeartbeats 2600000 in
/-- A unitary wall model induced from the indicated connected limit realizes
the two adjacent limits by normalized induction at zero. -/
theorem exists_adjacentSum_wallLeviLimit (hα : R.IsRealCartanRoot h α)
    (hR : R.IsConnectedRealPoints) (hΔ : R.IsPositiveSystem T Δ) (hs : IsSimpleRoot Δ β)
    (hβ : β ∉ S) (hd : R.IsDominant T Δ lam) (hz : R.rootPairing T lam β = 0)
    (hi : R.IsAnalyticallyIntegral T (lam - rho Δ)) (hr : R.IsRegularOnCompactRoots lam)
    (hn : (D).IsNondegenerateParameter t₁ (L lam) Γ) :
    ∃ τ : HilbertRepresentation.{v,max u v w} M, C.IsWallLeviLimit hh ht Q hQ S lam τ ∧
      τ.IsUnitary ∧ IsAdmissibleLC τ.action Q.zeroLevi.maximalCompact ∧
      ∃ δ₁ δ₂ : HilbertRepresentation.{v,max u v w} G, IsAdjacentLimitSum (Q.normalizedInduction τ 0) δ₁ δ₂ ∧
        R.IsLimitOfDiscreteSeries T lam Δ δ₁ ∧ R.IsLimitOfDiscreteSeries T lam (reversePositiveRoot Δ β) δ₂ ∧
        (R.IsFineLimit δ₁ ∧ δ₁.IsUnitary) ∧ (R.IsFineLimit δ₂ ∧ δ₂.IsUnitary) := by
  have hI := R.isInnerType_of_connectedSpace
  have hM := Q.zeroLevi_isInnerType_of_leviGroup (langlandsDecomposition A G R Q hI).2.2.1
  let := Q.zeroLevi.locallyCompactSpace_zeroGroup
  obtain ⟨σ,hw,hσ⟩ := C.exists_shiftedWallLeviSeries.{u,v,max u v w} hh hα ht Q hQ Measure.haar hΔ hs hd hz hi
  obtain ⟨F,hF⟩ := exists_hilbertBottomFactor.{u,v,max u v w} ht hΔ
    (isDominant_simpleWallShift ht hΔ hs hI) (isAnalyticallyIntegral_simpleWallShift ht hΔ hs)
  have he : strictParameterRoots ht (lam + μ) = S := by
    have hpos : R.positiveRootsFinset ht hΔ = insert β S := by
      ext x
      exact R.mem_positiveRootsFinset ht hΔ
    rw [(simpleWallShift_onePair ht hΔ hs hI hd hz hi).2.2.2, hpos, Finset.erase_insert hβ]
  have hw' := hw
  rw [he] at hw'
  obtain ⟨τ,hτ,hu,ha,htr⟩ := C.exists_translatedWallLeviLimit hh ht Q hQ hα hΔ hs hd hz hi hn hF hM hw' hσ
  refine ⟨τ,hτ,hu,ha,?_⟩
  exact C.exists_fine_limits_of_translatedWallSeries hh hα ht Q hQ hR hΔ hs hd hz hi hr hw hσ hF
    ⟨Q.isUnitary_normalizedInduction τ 0 hI hu (fun _ => rfl),
     Q.normalizedInductionOfAdmissible τ 0 ha,
     C.translation_normalizedInduction_wall hh ht Q hQ hΔ hs hd hz hi hF hσ.2.1 ha htr⟩

end RealReductiveGroup.RealCartanRootTriple
end Langlands.RealReductive
