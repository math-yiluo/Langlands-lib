import Langlands.Covering.KazhdanPatterson.KPLeviLocalTensor
import Langlands.Covering.KazhdanPatterson.KPLeviGenuineEvaluation
import Langlands.Representation.Compact.AdmissibleFiniteMultiplicityProof
import Langlands.Representation.Smooth.RenardCentralCharacterProof

/-! # Recognizing local metaplectic tensor products on global spaces -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection inl)
open ProductDetection (powerBlockHom)
open Langlands.FiniteTensor
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

/-- An irreducible admissible model with dense images in a subspace
of a unitary representation. -/
def HasUnitaryLocalModel {M U R : Type} [Group M] [TopologicalSpace M] [AddCommGroup U]
    [Module ℂ U] [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    (π : Representation ℂ M U) (ξ : Representation ℂ M R) (Z : Submodule ℂ R) : Prop :=
  π.IsIrreducible ∧ IsAdmissible π ∧ DenseLocalImages π ξ Z ∧
    ∀ g x y, inner ℂ (ξ g x) (ξ g y) = inner ℂ x y

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n] {B : BlockShape r}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id _)
    (B.leviEmbedding F)} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {d : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i))}
  {hB : 0 < B.length}
  {π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (d i).topology
    GenuineSmoothRep.{0,0,0} (inl (twistedBlockCocycle B κ H c i)) ε}
  {τ : letI := D.topology
    GenuineSmoothRep.{0,0,0} (leviPreimageCoefficientInclusion B σ) ε}

local notation "C" => twistedBlockCocycle B κ H c
local notation "N" => blockCoverPowerSubgroup B n κ H c
local notation "φ" => powerBlockHom B hA κ H c σ m hB
local notation "M" => leviPreimage B σ
local notation "P" => coveredLeviPowerSubgroup B n σ
local notation "T" => coveredLeviBlockPowerTensor B n σ hn D ε κ H c m hA d hB π

variable {E : Fin B.length → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  {W : ∀ i, Submodule ℂ (E i)} {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  {ρ : ∀ i, Representation ℂ (twistedBlockCocycle B κ H c i).Extension (E i)}
  {ξ : Representation ℂ (leviPreimage B σ) R} {Z : Submodule ℂ R}

/-- A nonzero continuous block map intertwining the determinant-power
actions forces the local Levi model to be a metaplectic tensor product. -/
theorem HasEquivariantBlockMap.metaplecticTensor
    (ht : HasEquivariantBlockMap ρ W ξ Z φ (N).subtype) :
    letI := D.topology
    letI : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
    (∀ i, DenseLocalImages (π i).obj.representation (ρ i) (W i)) →
    HasUnitaryLocalModel τ.obj.representation ξ Z →
    ∃ ω : Subgroup.center σ.Extension →* ℂˣ,
      IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA d hB π ω τ := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have : SecondCountableTopology σ.Extension := localSplit_secondCountableTopology σ D
  have : LocallyCompactSpace M :=
    ((B.isClosed_leviSubgroup F).preimage D.continuous_projection).locallyCompactSpace
  have : SigmaCompactSpace σ.Extension := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaCompactSpace M :=
    ((B.isClosed_leviSubgroup F).preimage D.continuous_projection).sigmaCompactSpace
  let : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
  intro hd hτ
  obtain ⟨hi,ha,hz,hu⟩ := hτ
  have hcen : coveredLeviAmbientCenter B σ ≤ Subgroup.center M := by
    intro z hz
    exact Subgroup.mem_center_iff.mpr fun g => Subtype.ext
      (Subgroup.mem_center_iff.mp (Subgroup.mem_subgroupOf.mp hz) g.val)
  obtain ⟨χ,hχ⟩ := (Renard.Smooth.centralCharacter.{0,0,0} M _ hcen).1
    _ τ.obj.representation τ.obj.isSmooth hi
  refine ⟨χ.comp (coveredLeviAmbientCenterEquiv B σ).symm.toMonoidHom,hi,
    fun z => hχ ((coveredLeviAmbientCenterEquiv B σ).symm z),?_⟩
  let J := coveredLeviPowerOpenSubgroup B n σ hn D
  have : LocallyCompactSpace P := J.isClosed.locallyCompactSpace
  have had : IsAdmissible (τ.obj.representation.comp (P).subtype) :=
    Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup τ.obj ha J
  let p := blockCoverPowerProjection B n hA κ H c σ m hB
  have he (a : N) (v : ∀ i, (π i).obj) :
      (T).obj.representation (p a) (PiTensorProduct.tprod ℂ v) =
        PiTensorProduct.tprod ℂ (fun i => (π i).obj.representation (a.val i) (v i)) := by
    have h := coveredLeviBlockPowerTensor_apply B n σ hn D ε κ H c m hA d hB π
      (blockCoverPowerCoordinates B n κ H c a)
    exact (LinearMap.congr_fun h _).trans (external_tprod _ _ _)
  obtain ⟨f,w,hw⟩ := ht.localize hd hz (P).subtype p
    (blockCoverPowerProjection_surjective B n hA κ H c σ m hB) (fun _ => rfl)
    (T).obj.representation (T).obj.isSmooth he hi had (fun g => hu g.val)
  exact ⟨SmoothRep.ofHom f,w,hw⟩

end Langlands.KazhdanPatterson
