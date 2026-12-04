import Langlands.Covering.KazhdanPatterson.OrderOneProductProof
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact
import Langlands.Covering.KazhdanPatterson.CoverParabolicCentralCharacter
import Langlands.Representation.Classification.ConstituentCompatibilityAlgebraicProof
import Langlands.Representation.Classification.SupercuspidalContragredientAux
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # Realizations and constituent transport for degree-one products -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory GeneralLinear ClosedSemidirect Classification
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F))
  (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))

set_option backward.isDefEq.respectTransparency.types false in
/-- An irreducible genuine representation of the covered Levi has a scalar
character on the copy of the ambient centre. -/
theorem exists_orderOneLeviCharacter
    (τ : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B)
    (hi : letI := D.topology; τ.obj.IsIrreducible) :
    letI := D.topology
    ∃ ω : Subgroup.center σ.Extension →* ℂˣ,
      HasScalarCharacter τ.obj.representation (Subgroup.inclusion (center_le_leviPreimage B σ)) ω := by
  let := D.topology
  let := D.isTopologicalGroup
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := LocalFieldTopology.t2Space F
  let := LocalFieldTopology.generalLinear_t2Space F r
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let := D.t2Space
  let := D.locallyCompactSpace
  let := D.totallyDisconnectedSpace
  let := sigmaCompactSpace_localCover σ D
  have hclosed : IsClosed (leviPreimage B σ : Set σ.Extension) :=
    (B.isClosed_leviSubgroup F).preimage D.continuous_projection
  let := hclosed.locallyCompactSpace
  let := hclosed.sigmaCompactSpace
  let Z := coveredLeviAmbientCenter B σ
  have hZ : Z ≤ Subgroup.center (leviPreimage B σ) := by
    intro z hz
    have hz' : z.val ∈ Subgroup.center σ.Extension := Subgroup.mem_subgroupOf.mp hz
    exact Subgroup.mem_center_iff.mpr (fun x => Subtype.ext (Subgroup.mem_center_iff.mp hz' x.val))
  obtain ⟨χ, hχ⟩ := (Renard.Smooth.centralCharacter.{u, v, v} (leviPreimage B σ) Z hZ).1
    τ.obj τ.obj.representation τ.obj.isSmooth hi
  let ω := χ.comp (coveredLeviAmbientCenterEquiv B σ).symm.toMonoidHom
  exact ⟨ω, fun z w => hχ ((coveredLeviAmbientCenterEquiv B σ).symm z) w⟩

variable (hn : ((1 : ℕ) : F) ≠ 0) (hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity 1 F))
  (H : Fˣ →* Fˣ →* rootsOfUnity 1 F) (c : ℤ)
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i))) (hB : 0 < B.length)
  (π : ∀ i, KPGenuineSmoothRep.{v, u} (twistedBlockCocycle B κ H c i) (Dᵢ i).topology ε)

local notation "Comparison" => NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
  (MonoidHom.id (rootsOfUnity 1 F)) (BlockShape.leviEmbedding B F)
local notation "IsTensor" => (fun m =>
  IsGenuineMetaplecticTensorProduct B 1 σ hn D ε κ H c m hA Dᵢ hB π)
local notation "linearBlocks" => (fun i : Fin B.length =>
  Functor.obj (orderOneToLinear (twistedBlockCocycle B κ H c i) (Dᵢ i) ε) (π i))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The block comparison cochain with constant value one, available because the
coefficient group is trivial. -/
def orderOneComparison : Comparison :=
  ⟨fun _ => 1, fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- In degree one the determinant-power subgroup is the whole covered Levi, so an
irreducible genuine representation of it is, on the same space, the restriction of an
irreducible genuine representation of the covered Levi. -/
theorem exists_orderOneLeviExtension
    (T : letI := D.topology
      GenuineSmoothRep.{u, u, v} (coveredLeviPowerCoefficientInclusion B 1 σ) ε)
    (hT : letI := D.topology; T.obj.IsIrreducible) :
    letI := D.topology
    ∃ τ : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B, τ.obj.IsIrreducible ∧
      ∃ (f : T.obj ⟶ ((coveredLeviPowerRestriction B 1 σ D ε).obj τ).obj) (x : T.obj),
        SmoothRep.hom f x ≠ 0 := by
  let := D.topology
  let φ : leviPreimage B σ ≃* coveredLeviPowerSubgroup B 1 σ :=
    { toFun := fun y => ⟨y, mem_coveredLeviPowerSubgroup_one B σ y⟩
      invFun := fun x => x.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Continuous (fun y : leviPreimage B σ =>
      (⟨y, mem_coveredLeviPowerSubgroup_one B σ y⟩ : coveredLeviPowerSubgroup B 1 σ)) :=
    continuous_id.subtype_mk _
  let τ : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B :=
    ⟨SmoothRep.of (T.obj.representation.comp φ.toMonoidHom)
      (isSmooth_comp φ.toMonoidHom hφ T.obj.isSmooth),
      GenuineSmoothRep.property_of_subsingleton (leviCoefficientInclusion σ B) ε _⟩
  have hi : τ.obj.IsIrreducible :=
    (CuspidalSupport.isIrreducible_comp_mulEquiv_iff T.obj.representation φ).2 hT
  let f : T.obj ⟶ ((coveredLeviPowerRestriction B 1 σ D ε).obj τ).obj :=
    SmoothRep.ofHom ⟨LinearMap.id, fun _ => rfl⟩
  let : T.obj.representation.IsIrreducible := hT
  let : Nontrivial T.obj := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (coveredLeviPowerSubgroup B 1 σ)) T.obj.representation.asModule
  obtain ⟨x, hx⟩ := exists_ne (0 : T.obj)
  exact ⟨τ, hi, f, x, hx⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
/-- In degree one the power tensor is irreducible: through the covered Levi equivalence
it is the ordinary external tensor of the irreducible transported blocks. -/
theorem orderOnePowerTensor_isIrreducible (m : Comparison)
    (hirr : ∀ i, letI := (Dᵢ i).topology; (π i).obj.IsIrreducible) :
    letI := D.topology
    (coveredLeviBlockPowerTensor B 1 σ hn D ε κ H c m hA Dᵢ hB π).obj.IsIrreducible := by
  let := D.topology
  let e := orderOneLeviEquiv σ D B
  let ψ : B.Levi F ≃* coveredLeviPowerSubgroup B 1 σ :=
    { toFun := fun b => ⟨e.symm b, mem_coveredLeviPowerSubgroup_one B σ (e.symm b)⟩
      invFun := fun x => e x.val
      left_inv := fun b => e.apply_symm_apply b
      right_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      map_mul' := fun a b => Subtype.ext (map_mul e.symm a b) }
  let U := (coveredLeviBlockPowerTensor B 1 σ hn D ε κ H c m hA Dᵢ hB π).obj
  let P := FiniteTensor.externalSmoothObject linearBlocks
  have hP : P.representation.IsIrreducible := orderOneExternalTensor_isIrreducible B linearBlocks
    (fun i => (orderOneToLinear_isIrreducible_iff _ _ ε (π i)).2 (hirr i))
  have ha (b : B.Levi F) : U.representation (ψ b) = P.representation b := by
    have h := orderOneBlockPowerTensor_action B σ D ε hn hA κ H c m Dᵢ hB π (ψ b)
    have hb : orderOneLeviEquiv σ D B (ψ b).val = b := e.apply_symm_apply b
    rw [hb] at h
    exact h
  let E : Representation.Equiv (U.representation.comp ψ.toMonoidHom) P.representation :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ U)
      (fun b => LinearMap.ext fun w => LinearMap.congr_fun (ha b) w)
  exact (CuspidalSupport.isIrreducible_comp_mulEquiv_iff U.representation ψ).1
    ((isIrreducible_iff_of_equiv E).2 hP)

/-- The ordinary tensor, transported to the covered Levi, realizes a metaplectic tensor
product for the character by which the ambient centre acts. -/
theorem exists_orderOneMetaplecticTensor
    (hirr : ∀ i, letI := (Dᵢ i).topology; (π i).obj.IsIrreducible) :
    ∃ (m : Comparison) (τ : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B)
      (ω : Subgroup.center σ.Extension →* ℂˣ), IsTensor m ω τ := by
  let := D.topology
  let m := orderOneComparison B σ κ H c
  obtain ⟨τ, hi, hf⟩ := exists_orderOneLeviExtension B σ D ε
    (coveredLeviBlockPowerTensor B 1 σ hn D ε κ H c m hA Dᵢ hB π)
    (orderOnePowerTensor_isIrreducible B σ D ε hn hA κ H c Dᵢ hB π m hirr)
  obtain ⟨ω, hω⟩ := exists_orderOneLeviCharacter B σ D ε τ hi
  exact ⟨m, τ, ω, hi, fun z w => hω z w, hf⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 400000 in
/-- A nonzero constituent with central character `ω` determines the character
of the inducing tensor in degree one, for either constituent relation. -/
theorem orderOneMetaplecticTensor_of_constituent
    (m : Comparison) (τ : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B)
    (χ ω : Subgroup.center σ.Extension →* ℂˣ) (hτ : IsTensor m χ τ)
    (X : KPGenuineSmoothRep.{max u v, u} σ D.topology ε)
    (hX : letI := D.topology; HasScalarCharacter X.obj.representation (Subgroup.center σ.Extension).subtype ω)
    (h : letI := D.topology
      let Q := ((kpNormalizedInduction σ D hn ε B).obj τ).obj.representation
      IsIrreducibleSocle Q X.obj.representation ∨ IsIrreducibleHead Q X.obj.representation) :
    IsTensor m ω τ := by
  let := D.topology
  have hI := kpNormalizedInduction_hasCentralCharacter σ D hn ε B χ τ (fun z w => hτ.2.1 z w)
  have hQ : HasScalarCharacter ((kpNormalizedInduction σ D hn ε B).obj τ).obj.representation
      (Subgroup.center σ.Extension).subtype χ := fun z w => hI z w
  have he : X.obj.IsIrreducible ∧
      HasScalarCharacter X.obj.representation (Subgroup.center σ.Extension).subtype χ := by
    rcases h with ⟨hi, j, hj, _⟩ | ⟨hi, q, hq, _⟩
    · exact ⟨hi, hQ.of_injective j hj⟩
    · exact ⟨hi, hQ.of_surjective q hq⟩
  let : X.obj.representation.IsIrreducible := he.1
  let : Nontrivial X.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ σ.Extension)
    X.obj.representation.asModule
  obtain ⟨x, hx⟩ := exists_ne (0 : X.obj)
  have hχω : χ = ω := MonoidHom.ext fun z =>
    Units.ext (smul_left_injective ℂ hx ((he.2 z x).symm.trans (hX z x)))
  subst hχω
  exact hτ

end Langlands.KazhdanPatterson
