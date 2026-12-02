import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Representation.Tensor.ProductFiltration

/-! # Isomorphism invariance in the factors of the metaplectic tensor product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe uF uA uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ z : A, z ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  {π π' : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε}

local notation "PowerTensor" => coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB
local notation "IsProduct" => IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB

set_option maxHeartbeats 1000000 in
/-- The determinant-power tensor carries isomorphisms of its block factors to an isomorphism
on the determinant-power subgroup of the covered Levi. -/
def coveredLeviBlockPowerTensorIso (iso : ∀ i,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    π i ≅ π' i) :
    letI : TopologicalSpace σ.Extension := D.topology
    (PowerTensor π).obj ≅ (PowerTensor π').obj := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  let Res := blockPowerRestriction B e ε κ H c Dᵢ
  let V := fun i => (Res i).obj (π i)
  let V' := fun i => (Res i).obj (π' i)
  let equiv := FiniteTensorFiltration.externalCongr
    (ρ := fun i => (V i).obj.representation) (σ := fun i => (V' i).obj.representation)
    (fun i => SmoothRep.equivOfIso ((genuineSmoothProperty _ ε).ι.mapIso ((Res i).mapIso (iso i))))
  refine SmoothRep.mkIso (Representation.Equiv.mk equiv.toLinearEquiv (fun g => ?_))
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  let j := coveredLeviPowerEquiv B e σ
  obtain ⟨x, hx⟩ := p.surjective (j.symm g)
  have hg : j (p.projection x) = g := (congrArg j hx).trans (j.apply_symm_apply g)
  rw [← hg]
  change equiv.toLinearEquiv.toLinearMap ∘ₗ
      (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj.representation
        (j (p.projection x)) =
    (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V').obj.representation
      (j (p.projection x)) ∘ₗ equiv.toLinearEquiv.toLinearMap
  rw [coveredLeviPowerTensor_projection, coveredLeviPowerTensor_projection]
  exact equiv.isIntertwining' x

set_option maxHeartbeats 1000000 in
/-- Replacing each factor by an isomorphic genuine representation preserves the metaplectic
tensor product predicate. -/
theorem IsGenuineMetaplecticTensorProduct.of_block_isos
    (iso : ∀ i, letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      π i ≅ π' i)
    {ω : Subgroup.center σ.Extension →* ℂˣ}
    {τ : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε}
    (hτ : IsProduct π ω τ) : IsProduct π' ω τ := by
  let : TopologicalSpace σ.Extension := D.topology
  let j := coveredLeviBlockPowerTensorIso B e σ he D ε κ H c m hexp Dᵢ hB iso
  obtain ⟨hirr, hcenter, f, x, hx⟩ := hτ
  refine ⟨hirr, hcenter, j.inv ≫ f, SmoothRep.hom j.hom x, ?_⟩
  change SmoothRep.hom (j.hom ≫ j.inv ≫ f) x ≠ 0
  rwa [Iso.hom_inv_id_assoc]

end Langlands.KazhdanPatterson
