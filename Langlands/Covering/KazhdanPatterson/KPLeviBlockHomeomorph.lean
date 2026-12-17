import Langlands.Covering.KazhdanPatterson.KPLeviContinuousBlock
import Langlands.Covering.KazhdanPatterson.LocalCoverMaps

/-! # The KP block isomorphism on power determinants as a homeomorphism -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open GeneralLinear Global Covering.GenuineAutomorphic
open _root_.Topology
attribute [local instance] trivialCoefficientAction

/-- A continuous map over a subspace of a common base is open when the
source projection is open and the target projection is continuous and locally injective. -/
theorem isOpenMap_over_restriction {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : X → Z} {q : Y → Z} (s : Set Z) (hp : IsOpenMap p) (hq : Continuous q)
    (hi : IsLocallyInjective q) (f : (p ⁻¹' s) → (q ⁻¹' s)) (hf : Continuous f)
    (he : ∀ x, q (f x).val = p x.val) : IsOpenMap f := by
  refine isOpenMap_of_locallyInjective_comp (p := s.restrictPreimage q) hf
    hq.restrictPreimage ?_ ?_
  · intro y
    obtain ⟨U,hU,hy,hinj⟩ := hi y.val
    exact ⟨Subtype.val ⁻¹' U,hU.preimage continuous_subtype_val,hy,
      fun _ hx _ hz h => Subtype.ext (hinj hx hz (congrArg Subtype.val h))⟩
  · have e : s.restrictPreimage q ∘ f = s.restrictPreimage p :=
      funext fun x => Subtype.ext (he x)
    rw [e]
    exact hp.restrictPreimage s

section Blocks
variable {K : Type*} [Field K] [NumberField K] {r : ℕ}
  {E : Type*} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} (B : BlockShape r) (i : Fin B.length)

theorem continuous_coveredBlockProjection (hp : Continuous p) :
    Continuous (coveredBlockProjection p B i) := by
  let f : coveredBlock p B i → AdelicGL K r := fun x => p x.val.val
  have hf : Continuous f := hp.comp (continuous_subtype_val.comp continuous_subtype_val)
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_matrix fun a b =>
      (Units.continuous_val.comp hf).matrix_elem (B.index i a) (B.index i b)
  · refine continuous_matrix fun a b => ?_
    apply ((Units.continuous_coe_inv.comp hf).matrix_elem (B.index i a) (B.index i b)).congr
    intro x
    change (p x.val.val)⁻¹ (B.index i a) (B.index i b) =
      (coveredBlockProjection p B i x)⁻¹ a b
    rw [← map_inv, ← map_inv]
    rfl

theorem isLocallyInjective_coveredBlockProjection (hp : IsLocallyInjective p) :
    IsLocallyInjective (coveredBlockProjection p B i) := by
  intro x
  obtain ⟨U,hU,hx,hinj⟩ := hp x.val.val
  refine ⟨(fun y : coveredBlock p B i => y.val.val) ⁻¹' U,
    hU.preimage (continuous_subtype_val.comp continuous_subtype_val),hx,?_⟩
  intro y hy z hz h
  apply Subtype.ext
  apply Subtype.ext
  apply hinj hy hz
  rw [← blockShapeSingleEmbedding_coveredBlockProjection y,
    ← blockShapeSingleEmbedding_coveredBlockProjection z, h]

end Blocks

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ r c)
  (B : BlockShape r) (X : ∀ i, KPTraceCoverData hζ (B.size i) c) (hr : 0 < r)
local notation "P" X:arg => kpNumberFieldAdelicProjection (KPTraceCoverData.datum X)

theorem continuous_idelePowerBlockEquiv (i : Fin B.length) :
    letI := C.topology
    letI := (X i).topology
    letI := C.datum.adelicTopology
    letI := (X i).datum.adelicTopology
    Continuous (C.idelePowerBlockEquiv B X hr i) := by
  let := C.topology
  let := (X i).topology
  let := C.datum.adelicTopology
  let := (X i).datum.adelicTopology
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply IsInducing.subtypeVal.continuous_iff.mpr
  exact (C.continuous_adelicBlockInclusion B X hr i).comp
    (show Continuous (Subgroup.inclusion (X i).idelePower_le_adelicPower) from
      continuous_subtype_val.subtype_mk _)

theorem isOpenMap_idelePowerBlockEquiv (i : Fin B.length) :
    letI := C.topology
    letI := (X i).topology
    letI := C.datum.adelicTopology
    letI := (X i).datum.adelicTopology
    IsOpenMap (C.idelePowerBlockEquiv B X hr i) := by
  let := C.topology
  let := (X i).topology
  let := C.group
  let := (X i).group
  let := C.datum.adelicTopology
  let := (X i).datum.adelicTopology
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph C.datum C.levels C.proj
  have hq := kpNumberFieldAdelicProjection_isOpenMap (X i).datum (X i).levels (X i).proj
  let s : Set (AdelicGL K (B.size i)) := {g | determinant g ∈ (powMonoidHom (α := Ideles K) n).range}
  exact isOpenMap_over_restriction s hq (continuous_coveredBlockProjection B i hp.continuous)
    (isLocallyInjective_coveredBlockProjection B i hp.isLocallyInjective)
    (C.idelePowerBlockEquiv B X hr i) (C.continuous_idelePowerBlockEquiv B X hr i)
    (C.idelePowerBlockEquiv_projection B X hr i)

/-- The adelic KP cover in a single block, restricted to idelic power
 determinants on both sides, as an isomorphism of topological groups. -/
def idelePowerBlockHomeomorph (i : Fin B.length) :
    letI := C.topology
    letI := (X i).topology
    letI := C.datum.adelicTopology
    letI := (X i).datum.adelicTopology
    (X i).idelePower ≃ₜ* coveredBlockPowerSubgroup (P C) B n i :=
  letI := C.topology
  letI := (X i).topology
  letI := C.datum.adelicTopology
  letI := (X i).datum.adelicTopology
  { C.idelePowerBlockEquiv B X hr i with
    continuous_toFun := C.continuous_idelePowerBlockEquiv B X hr i
    continuous_invFun := (C.idelePowerBlockEquiv B X hr i).toEquiv.continuous_symm_iff.mpr
      (C.isOpenMap_idelePowerBlockEquiv B X hr i) }

end KPTraceCoverData
end Langlands.KazhdanPatterson
