import Langlands.Covering.KazhdanPatterson.AmbientPowerLevi
import Langlands.Covering.KazhdanPatterson.ContinuousUnipotentSplittings
import Langlands.Covering.KazhdanPatterson.LocalCoverMaps
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex
import Langlands.Covering.KazhdanPatterson.SteinbergPushout

/-! # The open tensor quotient in the local covering topologies -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open Set Topology

attribute [local instance] trivialCoefficientAction

universe uF uA uV

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)

/-- The individual block cocycle with the common Kazhdan–Patterson twist. -/
abbrev twistedBlockCocycle (i : Fin B.length) : CentralTwoCocycle (GeneralLinear (B.size i) F) A :=
  (κ i).pointwiseMul (determinantTwist H c)

local notation "σᵢ" => (twistedBlockCocycle B κ H c)
local notation "Sᵢ" => (fun i => determinantPowerSubgroup e (B.size i) F)

/-- The determinant-power subgroup in an individual twisted block cover. -/
def powerFactorPreimage (i : Fin B.length) : Subgroup (σᵢ i).Extension :=
  (Sᵢ i).comap (projection (σᵢ i))

/-- The coefficients in the actual covered determinant-power block. -/
def powerFactorCoefficientInclusion (i : Fin B.length) : A →* powerFactorPreimage B e κ H c i :=
  (inl (σᵢ i)).codRestrict _ (fun a => by
    change projection (σᵢ i) (inl (σᵢ i) a) ∈ Sᵢ i
    rw [NormalizedTwoCocycle.Extension.projection_inl]
    exact Subgroup.one_mem _)

private def powerFactorEquiv (i : Fin B.length) :
    powerFactorPreimage B e κ H c i ≃* (blockPowerFactorCocycle B e κ H c i).Extension where
  toFun x := ⟨x.val.left, ⟨x.val.right, x.property⟩⟩
  invFun x := ⟨⟨x.left, x.right.val⟩, x.right.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)

/-- The tensor quotient with source the actual preimages in the separate block covers. -/
def localAmbientPowerPresentation (hB : 0 < B.length) :
    CentralProductPresentation (powerFactorCoefficientInclusion B e κ H c)
      (powerLeviCoefficientInclusion B e σ) := by
  let p := ambientPowerCentralProductPresentation B e σ κ H c m hexp hB
  let f := MulEquiv.piCongrRight (powerFactorEquiv B e κ H c)
  refine {
    projection := p.projection.comp f.toMonoidHom
    surjective := p.surjective.comp f.surjective
    project_coefficients := fun a => p.project_coefficients a
    kernel_coefficients := ?_ }
  intro x hx
  have hfx : f x ∈ p.projection.ker := hx
  obtain ⟨a, ha, hfa⟩ := p.kernel_coefficients (f x) hfx
  exact ⟨a, ha, f.injective hfa⟩

section Topology

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ))

/-- The determinant-power preimage in a block has the subspace topology of its cover. -/
abbrev powerFactorPreimageTopology (i : Fin B.length) (d : LocalSplitData (projection (σᵢ i))) :
    TopologicalSpace (powerFactorPreimage B e κ H c i) :=
  @instTopologicalSpaceSubtype (σᵢ i).Extension _ d.topology

/-- The ambient determinant-power preimage has the subspace topology of the ambient cover. -/
abbrev powerLeviPreimageTopology : TopologicalSpace (powerLeviPreimage B e σ) :=
  @instTopologicalSpaceSubtype σ.Extension _ D.topology

private def powerFactorProjection (i : Fin B.length) : powerFactorPreimage B e κ H c i →* Sᵢ i :=
  (projection (σᵢ i)).subgroupComap (Sᵢ i)

private theorem isEmbedding_blockPowerEmbedding : IsEmbedding (blockPowerEmbedding (F := F) B e) := by
  have hi : IsEmbedding (blockPowerInclusion (F := F) B e) :=
    IsEmbedding.piMap (fun _ => IsEmbedding.subtypeVal)
  have hj : IsEmbedding (B.leviEmbedding F) :=
    IsEmbedding.subtypeVal.comp (B.leviEquivContinuous F).toHomeomorph.isEmbedding
  exact hj.comp hi

include he in
/-- For the given local covering topologies the determinant-power tensor map is an open quotient. -/
theorem localAmbientPowerPresentation_isOpenQuotientMap
    (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (σᵢ i))) (hB : 0 < B.length) :
    @IsOpenQuotientMap _ _
      (@Pi.topologicalSpace _ _ (fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)))
      (powerLeviPreimageTopology B e σ D)
      (localAmbientPowerPresentation B e κ H c σ m hexp hB).projection := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i : Fin B.length, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  let : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  let : ∀ i : Fin B.length, IsTopologicalGroup (σᵢ i).Extension := fun i => (Dᵢ i).isTopologicalGroup
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  let J := blockPowerEmbedding (F := F) B e
  let Q := (projection σ).subgroupComap J.range
  let P : (∀ i, powerFactorPreimage B e κ H c i) →* BlockPowerLevi B e F :=
    MonoidHom.pi (fun i => (powerFactorProjection B e κ H c i).comp (Pi.evalMonoidHom _ i))
  have hJ : IsEmbedding J := isEmbedding_blockPowerEmbedding (F := F) B e
  have hP : Continuous P := by
    change Continuous (Pi.map fun i => powerFactorProjection B e κ H c i)
    exact Continuous.piMap (fun i => ((Dᵢ i).continuous_projection.comp continuous_subtype_val).subtype_mk _)
  have hpow (i : Fin B.length) : PowerMapOpenAtOne (powerFactorPreimage B e κ H c i) e := by
    let U := (determinantPowerOpenSubgroup e he (B.size i)).comap (projection (σᵢ i))
      (Dᵢ i).continuous_projection
    exact ((Dᵢ i).powerMapOpenAtOne (localFieldPowerMapOpenAtOne_generalLinear e he (B.size i))).openSubgroup U
  have hp : Continuous p.projection := by
    apply Continuous.subtype_mk
    exact D.continuous_lift_of_powerMapOpenAtOne (PowerMapOpenAtOne.pi hpow)
      σ.ker_projection_le_center (σ.ker_projection_pow e hexp)
      (J.comp P) (hJ.continuous.comp hP) ((powerLeviPreimage B e σ).subtype.comp p.projection)
      (fun _ => rfl)
  have hQ : Continuous Q := (D.continuous_projection.comp continuous_subtype_val).subtype_mk _
  have hQinj : IsLocallyInjective Q := by
    intro x
    obtain ⟨V, hV, hxV, hinj⟩ := D.isLocalHomeomorph_projection.isLocallyInjective x.val
    refine ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, hxV, ?_⟩
    intro y hy z hz heq
    exact Subtype.ext (hinj hy hz (congrArg Subtype.val heq))
  have hPopen : IsOpenMap P := by
    change IsOpenMap (Pi.map fun i => powerFactorProjection B e κ H c i)
    exact IsOpenMap.piMap
      (fun i => by
        change IsOpenMap ((Sᵢ i : Set _).restrictPreimage (projection (σᵢ i)))
        exact (Dᵢ i).isOpenMap_projection.restrictPreimage _) (by simp)
  have hcomp : IsOpenMap (Q ∘ p.projection) := hJ.toHomeomorph.isOpenMap.comp hPopen
  exact ⟨p.surjective, hp, isOpenMap_of_locallyInjective_comp hp hQ hQinj hcomp⟩

/-- The smooth genuine tensor of chosen determinant-power actions, on the actual covered Levi subgroup. -/
def localAmbientPowerTensor (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (σᵢ i)))
    (hB : 0 < B.length) (ε : FaithfulCoefficientCharacter A) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
      fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
    (∀ i, GenuineSmoothRep.{uA, max uF uA, uV} (powerFactorCoefficientInclusion B e κ H c i) ε) →
    GenuineSmoothRep.{uA, max uF uA, uV} (powerLeviCoefficientInclusion B e σ) ε := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  intro V
  exact centralProductGenuineTensor _ _ (localAmbientPowerPresentation B e κ H c σ m hexp hB)
    (fun i => (V i).obj.representation) ε (fun i => (V i).property)
    (localAmbientPowerPresentation_isOpenQuotientMap B e κ H c σ m hexp he D Dᵢ hB).isOpenMap
    (fun i => (V i).obj.isSmooth) hB

end Topology
end Langlands.KazhdanPatterson
