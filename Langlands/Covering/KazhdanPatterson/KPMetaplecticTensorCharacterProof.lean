import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCharacterStatement
import Langlands.Covering.KazhdanPatterson.KPTensorCharacterIndex
import Langlands.Covering.KazhdanPatterson.KPTensorCharacterTransfer
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorAdmissibility
import Langlands.BaseChange.ExternalTensorTwistedCharacter

/-! # Character values on the blockwise determinant-power subgroup -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open BaseChange

attribute [local instance] trivialCoefficientAction

namespace TensorCharacter

set_option quotPrecheck false

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (B : BlockShape r)

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "κ" => fun i => K (B.size i)
local notation "Γ" => ∀ i : Fin B.length, ((G) (B.size i)).Extension
local notation "N̂" => blockCoverPowerSubgroup B n κ H c

variable (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))

local notation "φ" => coarseLeviPowerMap K H c B m hB

set_option maxHeartbeats 1300000 in
private theorem assembly_topology (hn : (n : F) ≠ 0) :
    letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
    letI := (D r).topology
    IsOpen (N̂ : Set (Γ)) ∧ Continuous φ ∧ IsOpenMap φ ∧
      ∃ U : Subgroup N̂, IsOpen (U : Set N̂) ∧ Function.Injective ((φ).comp U.subtype) := by
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let : TopologicalSpace ((G) r).Extension := (D r).topology
  let Dᵢ := fun i => D (B.size i)
  let C : (N̂) ≃ₜ (∀ i, powerFactorPreimage B n κ H c i) :=
    { toEquiv := (blockCoverPowerCoordinates B n κ H c).toEquiv
      continuous_toFun := continuous_pi fun i =>
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_pi fun i =>
        continuous_subtype_val.comp (continuous_apply i)).subtype_mk _ }
  let j := coveredLeviPowerEquivContinuous B n ((G) r) (D r)
  have hp := localAmbientPowerPresentation_isOpenQuotientMap B n κ H c ((G) r) m
    (fun a => Subtype.ext a.property) hn (D r) Dᵢ hB
  have hj := (coveredLeviPowerOpenSubgroup B n ((G) r) hn (D r)).isOpen.isOpenEmbedding_subtypeVal
  refine ⟨?_, hj.continuous.comp (j.continuous.comp (hp.continuous.comp C.continuous)),
    hj.isOpenMap.comp (j.isOpenMap.comp (hp.isOpenMap.comp C.isOpenMap)), ?_⟩
  · have ho : IsOpen (Set.pi Set.univ fun i => (powerFactorPreimage B n κ H c i :
        Set ((G) (B.size i)).Extension)) :=
      isOpen_set_pi Set.finite_univ fun i _ => (blockPowerOpenSubgroup B n hn κ H c Dᵢ i).isOpen
    convert ho using 1
    ext x
    simpa only [Set.mem_pi, Set.mem_univ, true_implies, SetLike.mem_coe] using
      mem_blockCoverPowerSubgroup_iff B n κ H c x
  · let P : Subgroup (Γ) := Subgroup.pi Set.univ fun i => (Dᵢ i).lift.range
    have ho : IsOpen (P : Set (Γ)) :=
      isOpen_set_pi Set.finite_univ fun i _ => (Dᵢ i).isOpenEmbedding_lift.isOpen_range
    refine ⟨P.comap (N̂).subtype, ho.preimage continuous_subtype_val, ?_⟩
    intro x y he
    have hproj : B.leviEmbedding F (fun i => projection ((G) (B.size i)) (x.val.val i)) =
        B.leviEmbedding F (fun i => projection ((G) (B.size i)) (y.val.val i)) :=
      congrArg (fun z => projection ((G) r) (Subtype.val z)) he
    have h := B.leviEmbedding_injective F hproj
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have hi := congrFun h i
    obtain ⟨u, hu⟩ := (show x.val.val ∈ P from x.property) i (Set.mem_univ i)
    obtain ⟨v, hv⟩ := (show y.val.val ∈ P from y.property) i (Set.mem_univ i)
    rw [← hu, ← hv] at hi ⊢
    rw [(Dᵢ i).projects, (Dᵢ i).projects] at hi
    exact congrArg (Dᵢ i).lift (Subtype.ext hi)

end TensorCharacter

set_option maxHeartbeats 2500000 in
/-- The character of the metaplectic tensor product on determinant-power tuples,
with the ratio of local degree factors. -/
theorem kpMetaplecticTensorCharacter : KPMetaplecticTensorCharacterStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r B hB κ m π ω τ hirr hτ hπ hadm y a ha
  let := (D r).topology
  have := (D r).isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := (D r).t2Space
  have := (D r).locallyCompactSpace
  have := (D r).totallyDisconnectedSpace
  have : LocallyCompactSpace (leviPreimage B (G r)) :=
    ((B.isClosed_leviSubgroup F).preimage (D r).continuous_projection).locallyCompactSpace
  have hr : 0 < r := hB.trans_le B.length_le
  have hG := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  obtain ⟨k, hk, hs, ⟨e⟩⟩ := exists_piRepresentation_equiv_coarseLeviPowerMap
    K H c B m hB hn ε D hG hskew hrad π ω τ hr hirr hτ
  have hm := TensorCharacter.multiplier B K H c hζ hn hG hskew hrad hr hk hs
  let : ∀ i, TopologicalSpace (G (B.size i)).Extension := fun i => (D (B.size i)).topology
  have : ∀ i, IsTopologicalGroup (G (B.size i)).Extension :=
    fun i => (D (B.size i)).isTopologicalGroup
  have : ∀ i, T2Space (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_t2Space F (B.size i)
  have : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  have : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size i)
  have : ∀ i, T2Space (G (B.size i)).Extension := fun i => (D (B.size i)).t2Space
  have : ∀ i, LocallyCompactSpace (G (B.size i)).Extension :=
    fun i => (D (B.size i)).locallyCompactSpace
  have : ∀ i, TotallyDisconnectedSpace (G (B.size i)).Extension :=
    fun i => (D (B.size i)).totallyDisconnectedSpace
  have : ∀ i, SecondCountableTopology (G (B.size i)).Extension :=
    fun i => localSplit_secondCountableTopology _ (D (B.size i))
  have hext := hasTwistedCharacterValue_external (fun i => (π i).obj.representation) hπ
    (fun _ => 1) (fun i => (y i).val) a
    (fun i => (hasTwistedCharacterValue_one_iff _ _ _ _).mpr (ha i))
  rw [PiTensorProduct.map_one, hasTwistedCharacterValue_one_iff] at hext
  obtain ⟨hN, hcont, hopen, U, hu, hi⟩ := TensorCharacter.assembly_topology K H c B m hB D hn
  exact TensorCharacter.transfer_subgroup τ.obj.representation hadm _ _ _ hN
    (coarseLeviPowerMap K H c B m hB) hcont hopen U hu hi hk e _ hm
    ((blockCoverPowerCoordinates B n κ H c).symm y) hext

end Langlands.KazhdanPatterson
