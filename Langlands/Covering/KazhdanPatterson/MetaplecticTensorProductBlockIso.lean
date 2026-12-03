import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.KPWeakEquivalence
import Langlands.Representation.Tensor.ProductFiltration

/-! # Isomorphism invariance in the factors of the metaplectic tensor product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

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
local notation "Res" => blockPowerRestriction B e ε κ H c Dᵢ

set_option maxHeartbeats 1000000 in
/-- Isomorphisms of the restricted factors give an isomorphism of their determinant-power
tensors on the covered Levi. -/
def coveredLeviBlockPowerTensorIsoOfPowerRestrictions
    (iso : ∀ i, letI := powerFactorPreimageTopology B e κ H c i (Dᵢ i);
      (Res i).obj (π i) ≅ (Res i).obj (π' i)) :
    letI : TopologicalSpace σ.Extension := D.topology
    (PowerTensor π).obj ≅ (PowerTensor π').obj := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  let V := fun i => (Res i).obj (π i)
  let V' := fun i => (Res i).obj (π' i)
  let equiv := FiniteTensorFiltration.externalCongr
    (ρ := fun i => (V i).obj.representation) (σ := fun i => (V' i).obj.representation)
    (fun i => SmoothRep.equivOfIso ((genuineSmoothProperty _ ε).ι.mapIso (iso i)))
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
/-- The determinant-power tensor carries isomorphisms of its block factors to an isomorphism
on the determinant-power subgroup of the covered Levi. -/
def coveredLeviBlockPowerTensorIso
    (iso : ∀ i, letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      π i ≅ π' i) :
    letI : TopologicalSpace σ.Extension := D.topology
    (PowerTensor π).obj ≅ (PowerTensor π').obj :=
  coveredLeviBlockPowerTensorIsoOfPowerRestrictions B e σ he D ε κ H c m hexp Dᵢ hB
    (fun i => (Res i).mapIso (iso i))

set_option maxHeartbeats 1000000 in
/-- Replacing the block factors by representations with isomorphic determinant-power restrictions
preserves the metaplectic tensor predicate at the same ambient central character. -/
theorem IsGenuineMetaplecticTensorProduct.of_powerRestriction_isos
    (iso : ∀ i, letI := powerFactorPreimageTopology B e κ H c i (Dᵢ i);
      (Res i).obj (π i) ≅ (Res i).obj (π' i))
    {ω : Subgroup.center σ.Extension →* ℂˣ}
    {τ : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε}
    (hτ : IsProduct π ω τ) : IsProduct π' ω τ := by
  let : TopologicalSpace σ.Extension := D.topology
  let j := coveredLeviBlockPowerTensorIsoOfPowerRestrictions B e σ he D ε κ H c m hexp Dᵢ hB iso
  obtain ⟨hirr, hcenter, f, x, hx⟩ := hτ
  refine ⟨hirr, hcenter, j.inv ≫ f, SmoothRep.hom j.hom x, ?_⟩
  change SmoothRep.hom (j.hom ≫ j.inv ≫ f) x ≠ 0
  rwa [Iso.hom_inv_id_assoc]

set_option maxHeartbeats 1000000 in
/-- Replacing each factor by an isomorphic genuine representation preserves the metaplectic
tensor product predicate. -/
theorem IsGenuineMetaplecticTensorProduct.of_block_isos
    (iso : ∀ i, letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      π i ≅ π' i)
    {ω : Subgroup.center σ.Extension →* ℂˣ}
    {τ : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε}
    (hτ : IsProduct π ω τ) : IsProduct π' ω τ :=
  IsGenuineMetaplecticTensorProduct.of_powerRestriction_isos B e σ he D ε κ H c m hexp Dᵢ hB
    (fun i => (Res i).mapIso (iso i)) hτ

local notation "Block" i => twistedBlockCocycle B κ H c i

set_option maxHeartbeats 1000000 in
/-- A weak equivalence gives an isomorphism on the block determinant-power subgroup. -/
theorem nonempty_blockPowerRestrictionIso_of_weakEquivalence (i : Fin B.length)
    (h : letI := (Dᵢ i).topology;
      IsKPWeaklyEquivalent (inl (Block i)) (projection (Block i)) (Dᵢ i).continuous_projection
        (projection_inl (Block i)) e he ε (π i) (π' i)) :
    letI := powerFactorPreimageTopology B e κ H c i (Dᵢ i)
    Nonempty ((Res i).obj (π i) ≅ (Res i).obj (π' i)) := by
  let := (Dᵢ i).topology
  obtain ⟨χ, hχ, ⟨f⟩⟩ := h
  let C := Block i
  let p := projection C
  let Y := (kpDeterminantTwist (inl C) p (Dᵢ i).continuous_projection (projection_inl C)
    e he ε χ hχ).obj (π i)
  have hr : ((Res i).obj (π i)).obj.representation = ((Res i).obj Y).obj.representation := by
    ext g v
    have hg : kpDeterminantCharacter p χ g.val = 1 :=
      comap_determinantPowerSubgroup_le_ker_kpDeterminantCharacter p e χ hχ g.property
    change (π i).obj.representation g.val v =
      (kpDeterminantCharacter p χ g.val : ℂ) • (π i).obj.representation g.val v
    rw [hg, Units.val_one, one_smul]
  let E : (Res i).obj (π i) ≅ (Res i).obj Y :=
    ObjectProperty.isoMk _ (SmoothRep.mkIso (equivOfRepresentationEq hr))
  exact ⟨E ≪≫ (Res i).mapIso f⟩

set_option maxHeartbeats 1000000 in
/-- A factorwise weak equivalence preserves the tensor predicate for the same Levi representation
and ambient central character. -/
theorem IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences
    (h : ∀ i, letI := (Dᵢ i).topology;
      IsKPWeaklyEquivalent (inl (Block i)) (projection (Block i)) (Dᵢ i).continuous_projection
        (projection_inl (Block i)) e he ε (π i) (π' i))
    {ω : Subgroup.center σ.Extension →* ℂˣ}
    {τ : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε}
    (hτ : IsProduct π ω τ) : IsProduct π' ω τ :=
  IsGenuineMetaplecticTensorProduct.of_powerRestriction_isos B e σ he D ε κ H c m hexp Dᵢ hB
    (fun i => (nonempty_blockPowerRestrictionIso_of_weakEquivalence B e he ε κ H c Dᵢ i
      (h i)).some) hτ

end Langlands.KazhdanPatterson
