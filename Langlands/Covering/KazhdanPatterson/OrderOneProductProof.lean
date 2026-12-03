import Langlands.Covering.KazhdanPatterson.OrderOneProductStatement
import Langlands.Covering.KazhdanPatterson.OrderOneParabolicFunctorsProof
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.Smooth.RenardSigmaCompactSchurProof
import Langlands.Representation.Tensor.FiniteProperties

/-! # The external tensor and ordered product in degree one -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory GeneralLinear
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ}

/-- Projection transport preserves and reflects irreducibility. -/
theorem orderOneToLinear_isIrreducible_iff
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F))
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))
    (X : KPGenuineSmoothRep.{v, u} σ D.topology ε) :
    ((orderOneToLinear σ D ε).obj X).IsIrreducible ↔
      (letI := D.topology; X.obj.IsIrreducible) := by
  let := D.topology
  exact CuspidalSupport.isIrreducible_comp_mulEquiv_iff X.obj.representation
    (orderOneCoverEquiv σ D).symm.toMulEquiv

/-- The finite external tensor of irreducible smooth block representations is irreducible. -/
theorem orderOneExternalTensor_isIrreducible (B : BlockShape r)
    (A : ∀ i : Fin B.length, SmoothRep.{0, u, v} ℂ (GeneralLinear (B.size i) F))
    (hA : ∀ i, (A i).IsIrreducible) : (FiniteTensor.externalSmoothObject A).IsIrreducible := by
  let : ∀ i : Fin B.length, (A i).representation.IsIrreducible := hA
  apply FiniteTensor.isIrreducible_external (fun i => (A i).representation)
  intro i f
  let := LocalFieldTopology.generalLinear_sigmaCompactSpace F (B.size i)
  exact (countableDimensionalSchur _
    (Renard.Smooth.sigmaCompact_irreducible_rank_le_aleph0 _ (A i).isSmooth (hA i)) (hA i) f).exists

section PowerTensor

variable (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F))
  (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every covered Levi element satisfies the degree-one determinant-power condition. -/
theorem mem_coveredLeviPowerSubgroup_one (x : leviPreimage B σ) :
    x ∈ coveredLeviPowerSubgroup B 1 σ := by
  change coveredLeviBlockProjection B σ x ∈ (blockPowerQuotientMap B 1).ker
  apply (mem_blockPowerQuotientMap_ker_iff B 1 _).2
  intro i
  exact ⟨determinant (coveredLeviBlockProjection B σ x i), pow_one _⟩

variable (hn : ((1 : ℕ) : F) ≠ 0) (hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity 1 F))
  (H : Fˣ →* Fˣ →* rootsOfUnity 1 F) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id (rootsOfUnity 1 F)) (B.leviEmbedding F))
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i))) (hB : 0 < B.length)
  (π : ∀ i, KPGenuineSmoothRep.{v, u} (twistedBlockCocycle B κ H c i) (Dᵢ i).topology ε)

local notation "linearBlocks" => (fun i : Fin B.length =>
  Functor.obj (orderOneToLinear (twistedBlockCocycle B κ H c i) (Dᵢ i) ε) (π i))
local notation "powerTensor" => coveredLeviBlockPowerTensor B 1 σ hn D ε κ H c m hA Dᵢ hB π

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
/-- In degree one the action of the power tensor is the ordinary external tensor action
through block projection. -/
theorem orderOneBlockPowerTensor_action (x : coveredLeviPowerSubgroup B 1 σ) :
    letI := D.topology
    (powerTensor).obj.representation x =
      (FiniteTensor.externalSmoothObject linearBlocks).representation (orderOneLeviEquiv σ D B x.val) := by
  let := D.topology
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
  let : ∀ i, TopologicalSpace (powerFactorPreimage B 1 κ H c i) :=
    fun i => powerFactorPreimageTopology B 1 κ H c i (Dᵢ i)
  let p := localAmbientPowerPresentation B 1 κ H c σ m hA hB
  let E := coveredLeviPowerEquiv B 1 σ
  obtain ⟨z, hz⟩ := p.surjective (E.symm x)
  have he : E (p.projection z) = x := by rw [hz, E.apply_symm_apply]
  have hp : orderOneLeviEquiv σ D B (E (p.projection z)).val =
      fun i => projection (twistedBlockCocycle B κ H c i) (z i).val := by
    apply B.leviEmbedding_injective F
    change B.leviEmbedding F (coveredLeviBlockProjection B σ (E (p.projection z)).val) = _
    rw [leviEmbedding_coveredLeviBlockProjection]
    rfl
  let V := fun i => (blockPowerRestriction B 1 ε κ H c Dᵢ i).obj (π i)
  rw [← he]
  change (coveredLeviPowerTensor B 1 σ hn D ε κ H c m hA Dᵢ hB V).obj.representation
    (E (p.projection z)) = _
  rw [coveredLeviPowerTensor_projection B 1 σ hn D ε κ H c m hA Dᵢ hB V z, hp]
  change FiniteTensor.external (fun i => (π i).obj.representation.comp
      (powerFactorPreimage B 1 κ H c i).subtype) z =
    FiniteTensor.external (fun i => (π i).obj.representation.comp
      (orderOneCoverEquiv (twistedBlockCocycle B κ H c i) (Dᵢ i)).symm.toMonoidHom)
      (fun i => projection (twistedBlockCocycle B κ H c i) (z i).val)
  change PiTensorProduct.map (fun i => (π i).obj.representation (z i).val) =
    PiTensorProduct.map (fun i => (π i).obj.representation
      ((orderOneCoverEquiv (twistedBlockCocycle B κ H c i) (Dᵢ i)).symm
        (projection (twistedBlockCocycle B κ H c i) (z i).val)))
  congr 1
  funext i
  rw [← orderOneCoverEquiv_apply _ (Dᵢ i), ContinuousMulEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
/-- A degree-one metaplectic tensor witness identifies the transported Levi object with
the ordinary external tensor product. -/
theorem orderOneLeviTensor_iso
    (hirr : ∀ i, letI := (Dᵢ i).topology; (π i).obj.IsIrreducible)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B 1 σ hn D ε κ H c m hA Dᵢ hB π ω τ) :
    Nonempty ((orderOneLeviToLinear σ D B ε).obj τ ≅ FiniteTensor.externalSmoothObject linearBlocks) := by
  let := D.topology
  obtain ⟨hτirr, _, f, x, hx⟩ := hτ
  let e := orderOneLeviEquiv σ D B
  let τ₀ := (orderOneLeviToLinear σ D B ε).obj τ
  let P := FiniteTensor.externalSmoothObject linearBlocks
  have : τ₀.representation.IsIrreducible :=
    (CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ.obj.representation e.symm.toMulEquiv).2 hτirr
  have : P.representation.IsIrreducible := orderOneExternalTensor_isIrreducible B linearBlocks
    (fun i => (orderOneToLinear_isIrreducible_iff _ _ ε (π i)).2 (hirr i))
  let g : P.representation.IntertwiningMap τ₀.representation :=
    { toLinearMap := (SmoothRep.hom f).toLinearMap
      isIntertwining' := fun b => by
        apply LinearMap.ext
        intro w
        let y : coveredLeviPowerSubgroup B 1 σ :=
          ⟨e.symm b, mem_coveredLeviPowerSubgroup_one B σ (e.symm b)⟩
        have h := (SmoothRep.hom f).isIntertwining _ _ y w
        have ha := orderOneBlockPowerTensor_action B σ D ε hn hA κ H c m Dᵢ hB π y
        change (SmoothRep.hom f) ((powerTensor).obj.representation y w) =
          τ.obj.representation (e.symm b) (SmoothRep.hom f w) at h
        rw [ha, show e y.val = b from e.apply_symm_apply b] at h
        exact h }
  have hg : g ≠ 0 := by
    intro h
    apply hx
    exact congrArg (fun k : P.representation.IntertwiningMap τ₀.representation => k x) h
  exact ⟨(SmoothRep.mkIso (g.ofBijective
    ((Representation.IsIrreducible.bijective_or_eq_zero g).resolve_right hg))).symm⟩

end PowerTensor

/-- The exact degree-one product comparison in both published universes. -/
theorem orderOneProduct : OrderOneProductStatement.{u, v} := by
  intro F _ _ _ _ r B hB K H c D ε m π hirr ω τ hτ
  let σ := (K r).pointwiseMul (determinantTwist H c)
  let κ := fun i : Fin B.length => K (B.size i)
  let hn : ((1 : ℕ) : F) ≠ 0 := by simp
  let hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1 := fun _ => Subsingleton.elim _ _
  obtain ⟨j⟩ := orderOneLeviTensor_iso B σ (D r) ε hn hA κ H c m
    (fun i => D (B.size i)) hB π hirr ω τ hτ
  obtain ⟨i⟩ := (orderOneParabolicFunctors.{u, v} F r σ (D r) ε B).1
  let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
  exact ⟨⟨j⟩, ⟨i.app τ ≪≫ (T.normalizedParabolicInductionFunctor B).mapIso j⟩⟩

end Langlands.KazhdanPatterson
