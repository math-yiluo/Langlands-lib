import Langlands.BushnellKutzko.SplitTypeJacquet.CutIntertwining
import Langlands.BushnellKutzko.SplitTypeJacquet.CutJacquet
import Langlands.BushnellKutzko.BetaExtensionTwistStatement
import Langlands.BushnellKutzko.SimpleCharacterCentralizer
import Langlands.BushnellKutzko.GLSimpleTypes

/-! # Jacquet nonvanishing for separated positive-level split types -/

noncomputable section

open ValuativeRel
open scoped Pointwise

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uπ uρ

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

local notation "V" => (Fin n → F)
local notation "G" => (Module.End F V)ˣ
local notation "GL" => GeneralLinear n F

private local instance endTopology : TopologicalSpace (Module.End F V) :=
  moduleTopology F (Module.End F V)
private local instance endTopologicalRing : IsTopologicalRing (Module.End F V) :=
  IsModuleTopology.isTopologicalRing F (Module.End F V)

private theorem smoothRepresentation_tprod {J : Subgroup G}
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {κ : Representation ℂ J W₁} {ξ : Representation ℂ J W₂}
    (hκ : IsSmoothRepresentation κ) (hξ : IsSmoothRepresentation ξ) :
    IsSmoothRepresentation (κ.tprod ξ) := by
  obtain ⟨L, k, hk⟩ := hκ
  obtain ⟨L', k', hk'⟩ := hξ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨N, hN⟩ := LatticeChain.exists_endFiltration_le hϖ L' L k'
  let d := max k N.toNat
  refine ⟨L, d, fun x hx => ?_⟩
  have hkd : k ≤ d := le_max_left _ _
  have hNd : N ≤ (d : ℤ) := (Int.self_le_toNat N).trans (by exact_mod_cast le_max_right k N.toNat)
  have hx' : (x : G) ∈ L'.unitFiltration k' := by
    have hmem := hN (L.endFiltration_antitone hNd hx.2.2)
    have hmemO := L'.mem_order_iff_mem_endFiltration.mpr
      (L'.endFiltration_antitone (show (0 : ℤ) ≤ k' by positivity) hmem)
    have hxval : (x.1 : Module.End F V) ∈ L'.order := by
      simpa only [sub_add_cancel] using add_mem hmemO (one_mem L'.order)
    have hinv := (L.unitFiltration d).inv_mem hx
    have hmemInv := hN (L.endFiltration_antitone hNd hinv.2.2)
    have hmemInvO := L'.mem_order_iff_mem_endFiltration.mpr
      (L'.endFiltration_antitone (show (0 : ℤ) ≤ k' by positivity) hmemInv)
    refine ⟨hxval, ?_, hmem⟩
    simpa only [sub_add_cancel] using add_mem hmemInvO (one_mem L'.order)
  rw [Representation.tprod_apply, hk x (L.unitFiltration_antitone hkd hx), hk' x hx']
  exact TensorProduct.map_id

/-- A nonzero containment map on a matrix subgroup transports to any isomorphic pair
on the automorphism group. -/
theorem exists_aut_intertwiner_of_containsType
    (π : SmoothRep.{0, uF, uπ} ℂ GL) {K : Subgroup GL}
    (ρ₀ : SmoothRep.{0, uF, uρ} ℂ K) (hc : ContainsType π ρ₀)
    {J : Subgroup G} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ J W) (hpair : IsPairIsomorphic (glRepresentationToAut ρ₀) ρ) :
    ∃ Φ : ρ.IntertwiningMap ((π.representation.comp
      (generalLinearToLinContinuous (F := F) (n := n)).symm.toMonoidHom).comp J.subtype), Φ ≠ 0 := by
  obtain ⟨hK, ⟨e⟩⟩ := hpair
  obtain ⟨f, hf⟩ := hc
  let toK := (MulEquiv.subgroupCongr hK).symm.trans (glSubgroupToAutEquiv K).symm
  have hsub (j : J) : (toK j : GL) =
      (generalLinearToLinContinuous (F := F) (n := n)).symm (j : G) := by
    apply (Matrix.GeneralLinearGroup.toLin : GL ≃* G).injective
    have h := congrArg (fun x : glSubgroupToAut K => (x : G))
      ((glSubgroupToAutEquiv K).apply_symm_apply ((MulEquiv.subgroupCongr hK).symm j))
    change Matrix.GeneralLinearGroup.toLin (toK j : GL) =
      Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.toLin.symm (j : G))
    rwa [MulEquiv.apply_symm_apply]
  let Φ : ρ.IntertwiningMap ((π.representation.comp
      (generalLinearToLinContinuous (F := F) (n := n)).symm.toMonoidHom).comp J.subtype) :=
    ⟨f.toLinearMap ∘ₗ e.symm.toLinearEquiv.toLinearMap, fun j => LinearMap.ext fun w => by
      change f (e.symm (ρ j w)) = π.representation
        ((generalLinearToLinContinuous (F := F) (n := n)).symm (j : G)) (f (e.symm w))
      rw [← hsub j]
      exact (congrArg f (e.symm.toIntertwiningMap.isIntertwining _ _ j w)).trans
        (f.isIntertwining _ _ (toK j) (e.symm w))⟩
  refine ⟨Φ, fun hz => hf (Representation.IntertwiningMap.ext (LinearMap.ext fun w => ?_))⟩
  have h := LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hz) (e w)
  change f (e.symm (e w)) = 0 at h
  rw [Representation.Equiv.symm_apply_apply] at h
  exact h

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Under the beta-extension twist identity, a type whose cuspidal layer labels are separated
across a proper cut gives Jacquet nonvanishing. -/
theorem jacquet_of_separatedFactors
    (htwist : BetaExtensionTwistStatement.{uF, uF, 0, 0, 0}) (hn : 0 < n)
    (ψ : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψ)
    (S : Stratum 𝒪[F] F V) (hr : S.r = 0) (hS : S.IsSimple) (q : S.DefiningSequenceChoice)
    (θ : simpleHGroup S.chain S.n S.b q.tail 1 →* ℂˣ)
    (hθ : θ ∈ simpleCharacters ψ S.chain S.n S.b q.tail 0)
    {dη dκ dξ : ℕ}
    (η : Representation ℂ (simpleJGroup S.chain S.n S.b q.tail 1) (Fin dη → ℂ))
    (hη : IsHeisenbergRepresentation S.chain S.n S.b q.tail θ η)
    (κ : Representation ℂ (simpleJ S.chain S.n S.b q.tail) (Fin dκ → ℂ))
    (hκ : IsBetaExtension S.chain S.n S.b q.tail η κ)
    (ξ : Representation ℂ (simpleJ S.chain S.n S.b q.tail) (Fin dξ → ℂ))
    (hξsm : IsSmoothRepresentation ξ)
    (hξtriv : ∀ x : simpleJ S.chain S.n S.b q.tail,
      (x : G) ∈ simpleJGroup S.chain S.n S.b q.tail 1 → ξ x = 1)
    (π : SmoothRep.{0, uF, uπ} ℂ GL)
    (Φ : (κ.tprod ξ).IntertwiningMap ((π.representation.comp
      (generalLinearToLinContinuous (F := F) (n := n)).symm.toMonoidHom).comp
      (simpleJ S.chain S.n S.b q.tail).subtype)) (hΦ : Φ ≠ 0) :
    let E := elementAlgebra S.b
    letI : Field E := hS.1.1.fst.toField
    letI : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
    haveI := subfieldIntegers_isDiscreteValuationRing F E
    let C := S.chain.subfieldChain E hS.1.1.snd
    let ι := (Subgroup.inclusion (relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail)).comp
        (S.chain.relativeUnitFiltrationEquiv hS.1.1.snd (adjoin_elementGenerator S.b) 0).toMonoidHom
    ∀ (a : C.CuspidalLayerData) (_ : Representation.Equiv (ξ.comp ι) a.inflation)
      (j : ℕ), 0 < j → j < C.period →
      (∀ i i' : Fin C.period, (i : ℕ) < j → j ≤ (i' : ℕ) → a.factorClass i ≠ a.factorClass i') →
      HasProperJacquetModule π.representation := by
  let E := elementAlgebra S.b
  let : Field E := hS.1.1.fst.toField
  let : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  let : IsDiscreteValuationRing (subfieldIntegers F E) := subfieldIntegers_isDiscreteValuationRing F E
  let := subfieldIntegers_isFractionRing F E
  let : TopologicalSpace E :=
    (LocalField.FiniteExtension.normedField F E).toNormedField.toUniformSpace.toTopologicalSpace
  let : ValuativeRel E := LocalField.FiniteExtension.valuativeRel F E
  let : IsNonarchimedeanLocalField E := LocalField.FiniteExtension.isLocalField F E
  let hE := hS.1.1.snd
  let L := S.chain
  let J := simpleJ L S.n S.b q.tail
  let C := L.subfieldChain E hE
  let inc := Subgroup.inclusion (relativeUnitFiltration_le_simpleJ L S.n S.b q.tail)
  let ι := inc.comp (L.relativeUnitFiltrationEquiv hE (adjoin_elementGenerator S.b) 0).toMonoidHom
  change ∀ (a : C.CuspidalLayerData) (_ : Representation.Equiv (ξ.comp ι) a.inflation)
      (j : ℕ), 0 < j → j < C.period →
      (∀ i i' : Fin C.period, (i : ℕ) < j → j ≤ (i' : ℕ) → a.factorClass i ≠ a.factorClass i') →
      HasProperJacquetModule π.representation
  intro a e j hj₀ hj hsep
  let φ := subfieldIntegerEquiv F E
  have hφ : ∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a := fun _ => rfl
  let : FiniteDimensional E V := C.finiteDimensional
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdim : 0 < Module.finrank E V := Module.finrank_pos
  obtain ⟨m, hV⟩ : ∃ m, Module.finrank E V = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hdim).symm⟩
  have hβ := subfieldEmbedding_elementGenerator S.b hS.1.1.fst
  have haI := isIrreducible_inflation φ hφ L hE a hV
  have hξI : ξ.IsIrreducible := FiniteRepresentation.SplitDegree.isIrreducible_of_comp ξ ι
    ((Weil.IsomorphismInvariance.irreducible_iff e).mpr haI)
  obtain ⟨htw, _, hirr⟩ := htwist F V ψ hψ S hr hS q θ hθ _ η hη _ κ hκ _ ξ hξI hξtriv
  let := hirr
  let : IsSimpleModule (MonoidAlgebra ℂ (C.unitFiltration 0)) a.inflation.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule a.inflation).mp haI
  let : Nontrivial (PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ)) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.unitFiltration 0)) a.inflation.asModule
  have hmid : {y : G | y ∈ centralizerUnitGroup S.b ∧
      y ∈ representationSelfIntertwining (ξ.comp inc)} =
        relativeEndUnits E '' representationSelfIntertwining a.inflation := by
    ext y
    let c := relativeEndUnitEquiv S.b hS.1.1.fst
    have ht (b : (Module.End E V)ˣ) :
        b ∈ representationSelfIntertwining a.inflation ↔
          relativeEndUnits E b ∈ representationSelfIntertwining (ξ.comp inc) :=
      intertwines_inflation_iff L hE (adjoin_elementGenerator S.b)
        (relativeUnitFiltration_le_simpleJ L S.n S.b q.tail) ξ e b
    constructor
    · rintro ⟨hcent, hy⟩
      obtain ⟨b, hb⟩ := c.surjective ⟨y, hcent⟩
      have hb' : relativeEndUnits E b = y := congrArg Subtype.val hb
      exact ⟨b, (ht b).mpr (hb' ▸ hy), hb'⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(c b).property, (ht b).mp hb⟩
  change representationSelfIntertwining (κ.tprod ξ) =
    ((J : Set G) * {y : G | y ∈ centralizerUnitGroup S.b ∧
      y ∈ representationSelfIntertwining (ξ.comp inc)}) * (J : Set G) at htw
  rw [hmid] at htw
  have hJO : J ≤ L.unitFiltration 0 := simpleJGroup_le_unitFiltration L S.n S.b q.tail 0
  have hUB : ∀ g : (Module.End E V)ˣ, g ∈ C.unitFiltration 0 → relativeEndUnits E g ∈ J :=
    fun g hg => (ι ⟨g, hg⟩).property
  have hj' : j < (centralizerChain φ hφ L hE).period := by
    rwa [centralizerChain_period]
  have hcontr := isTypeContraction_zetaE φ hφ S hr hS q hβ hE a hV j
  obtain ⟨hI, hsupp⟩ := intertwines_cut_and_support φ hφ L hE a hV j hj' hsep hJO hUB hcontr
    (κ.tprod ξ) htw
  exact jacquet_of_cut_support φ hφ S hr hS q hβ hE a hV hj₀ hj' (κ.tprod ξ)
    (smoothRepresentation_tprod hκ.2.1 hξsm) hI hsupp π Φ hΦ

end Langlands.BushnellKutzko.SplitTypeJacquet
