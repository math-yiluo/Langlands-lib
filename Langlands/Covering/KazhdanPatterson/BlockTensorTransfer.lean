import Langlands.Covering.KazhdanPatterson.BlockCoverConjugation
import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Representation.Clifford.FiniteIndexTransfer
import Langlands.Representation.Schur.CountableDimensionProof
import Langlands.Representation.Tensor.FiniteProperties

/-! # The block tensor product as a representation of the product of the block covers

The block tensor on the determinant-power subgroup of the covered Levi pulls back along the
projection from determinant-power tuples to the restriction of the whole-block external tensor.
Conjugation by the lift of a tuple of block-cover elements matches blockwise conjugation on
determinant-power tuples. If two representations of the covered Levi receive nonzero
intertwiners from the block tensor on restriction to the determinant-power subgroup, there is
a nonzero intertwiner from the first restriction to the second when the first representation
and the whole-block external tensor are irreducible.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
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
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε)

/-- The image of a tuple of determinant-power blocks acts on the block tensor product by the
external tensor product of the block representations. -/
theorem coveredLeviBlockPowerTensor_apply (y : ∀ i, powerFactorPreimage B e κ H c i) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
    (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj.representation
        (coveredLeviPowerEquiv B e σ
          ((localAmbientPowerPresentation B e κ H c σ m hexp hB).projection y)) =
      FiniteTensor.external (fun i => (π i).obj.representation)
        (fun i => (y i : (twistedBlockCocycle B κ H c i).Extension)) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact coveredLeviPowerTensor_projection B e σ he D ε κ H c m hexp Dᵢ hB _ y

/-- The external tensor product of irreducible genuine smooth block representations is
irreducible, by Schur's lemma in countable dimension. -/
theorem isIrreducible_blockCoverExternal [Countable A]
    (hπ : ∀ i : Fin B.length,
      letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      (π i).obj.IsIrreducible) :
    letI : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
    (FiniteTensor.external (fun i => (π i).obj.representation)).IsIrreducible := by
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
  have : ∀ i, (π i).obj.representation.IsIrreducible := hπ
  refine FiniteTensor.isIrreducible_external _ fun i φ => ?_
  exact (countableDimensionalSchur (π i).obj.representation
    (localSplit_rank_le_aleph0 _ (Dᵢ i) _ (π i).obj.isSmooth (hπ i)) (hπ i) φ).exists

/-- Conjugation by the lift of a tuple of blocks on the block tensor product is conjugation by
the external tensor product of the block representations. -/
theorem coveredLeviBlockPowerTensor_conj :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension :=
      fun i => (Dᵢ i).topology
    ∀ (w : ∀ i, (twistedBlockCocycle B κ H c i).Extension)
      (h h' : coveredLeviPowerSubgroup B e σ),
      (h' : leviPreimage B σ) = blockCoverLift B κ H c σ m w * h *
        (blockCoverLift B κ H c σ m w)⁻¹ →
      FiniteTensor.external (fun i => (π i).obj.representation) w ∘ₗ
          (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj.representation h =
        (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj.representation h' ∘ₗ
          FiniteTensor.external (fun i => (π i).obj.representation) w := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
  intro w h h' hh'
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  obtain ⟨y, hy⟩ := p.surjective ((coveredLeviPowerEquiv B e σ).symm h)
  have hyh : coveredLeviPowerEquiv B e σ (p.projection y) = h := by
    rw [hy, MulEquiv.apply_symm_apply]
  subst hyh
  let x : ∀ i, (twistedBlockCocycle B κ H c i).Extension := fun i => (y i : _)
  have hx : x ∈ blockCoverPowerSubgroup B e κ H c :=
    (mem_blockCoverPowerSubgroup_iff B e κ H c x).mpr fun i => (y i).property
  have hwx : w * x * w⁻¹ ∈ blockCoverPowerSubgroup B e κ H c :=
    Subgroup.Normal.conj_mem inferInstance x hx w
  let y' : ∀ i, powerFactorPreimage B e κ H c i := fun i =>
    ⟨(w * x * w⁻¹) i, (mem_blockCoverPowerSubgroup_iff B e κ H c _).mp hwx i⟩
  have h'eq : h' = coveredLeviPowerEquiv B e σ (p.projection y') := by
    apply Subtype.ext
    rw [hh']
    exact blockCoverLift_conj B e κ H c σ m hexp w x hx
  rw [h'eq, coveredLeviBlockPowerTensor_apply, coveredLeviBlockPowerTensor_apply]
  have key : FiniteTensor.external (fun i => (π i).obj.representation) (w * x) =
      FiniteTensor.external (fun i => (π i).obj.representation) (w * x * w⁻¹ * w) := by
    congr 1
    group
  rw [map_mul, map_mul] at key
  exact key

/-- On tuples of determinant-power blocks, the external tensor product of the block
representations acts through the block tensor product. -/
theorem exists_coveredLeviBlockPowerTensor_eq :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension :=
      fun i => (Dᵢ i).topology
    ∀ w : blockCoverPowerSubgroup B e κ H c, ∃ h : coveredLeviPowerSubgroup B e σ,
      FiniteTensor.external (fun i => (π i).obj.representation) w =
        (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj.representation h := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
  intro w
  let y : ∀ i, powerFactorPreimage B e κ H c i := fun i =>
    ⟨(w : ∀ i, (twistedBlockCocycle B κ H c i).Extension) i,
      (mem_blockCoverPowerSubgroup_iff B e κ H c _).mp w.property i⟩
  exact ⟨coveredLeviPowerEquiv B e σ ((localAmbientPowerPresentation B e κ H c σ m hexp hB).projection y),
    (coveredLeviBlockPowerTensor_apply B e σ he D ε κ H c m hexp Dᵢ hB π y).symm⟩

/-- Conversely, every element of the determinant-power subgroup of the covered Levi acts on the
block tensor product as an element of the determinant-power subgroup of the product of the block
covers. -/
theorem exists_blockCoverPowerSubgroup_eq :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension :=
      fun i => (Dᵢ i).topology
    ∀ h : coveredLeviPowerSubgroup B e σ, ∃ w : blockCoverPowerSubgroup B e κ H c,
      (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj.representation h =
        FiniteTensor.external (fun i => (π i).obj.representation) w := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
  intro h
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  obtain ⟨y, hy⟩ := p.surjective ((coveredLeviPowerEquiv B e σ).symm h)
  have hyh : coveredLeviPowerEquiv B e σ (p.projection y) = h := by
    rw [hy, MulEquiv.apply_symm_apply]
  subst hyh
  let x : ∀ i, (twistedBlockCocycle B κ H c i).Extension := fun i => (y i : _)
  exact ⟨⟨x, (mem_blockCoverPowerSubgroup_iff B e κ H c x).mpr fun i => (y i).property⟩,
    coveredLeviBlockPowerTensor_apply B e σ he D ε κ H c m hexp Dᵢ hB π y⟩

/-- If two representations of the covered Levi receive nonzero intertwiners from the block tensor
on restriction to the determinant-power subgroup, there is a nonzero intertwiner from the first
restriction to the second when the first representation and the whole-block external tensor are
irreducible. -/
theorem exists_coveredLeviPowerRestriction_intertwining :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension :=
      fun i => (Dᵢ i).topology
    (FiniteTensor.external (fun i => (π i).obj.representation)).IsIrreducible →
    ∀ (τ τ' : GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε),
      τ.obj.IsIrreducible →
      ∀ (f : (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj ⟶
          ((coveredLeviPowerRestriction B e σ D ε).obj τ).obj)
        (x : (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj),
        SmoothRep.hom f x ≠ 0 →
      ∀ (f' : (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj ⟶
          ((coveredLeviPowerRestriction B e σ D ε).obj τ').obj)
        (x' : (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj),
        SmoothRep.hom f' x' ≠ 0 →
      ∃ P : IntertwiningMap
          (τ.obj.representation.comp (coveredLeviPowerSubgroup B e σ).subtype)
          (τ'.obj.representation.comp (coveredLeviPowerSubgroup B e σ).subtype), P ≠ 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
  intro hρ τ τ' hτ f x hx f' x' hx'
  have : (blockCoverPowerSubgroup B e κ H c).FiniteIndex :=
    blockCoverPowerSubgroup_finiteIndex B e κ H c he
  have : (coveredLeviPowerSubgroup B e σ).FiniteIndex :=
    coveredLeviPowerSubgroup_finiteIndex B e σ he
  have hf : SmoothRep.hom f ≠ 0 := fun h0 => hx (by rw [h0]; rfl)
  have hf' : SmoothRep.hom f' ≠ 0 := fun h0 => hx' (by rw [h0]; rfl)
  exact Clifford.exists_intertwining_comp_subtype (coveredLeviPowerSubgroup B e σ)
    (blockCoverPowerSubgroup B e κ H c) _ hρ
    (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj.representation
    (exists_coveredLeviBlockPowerTensor_eq B e σ he D ε κ H c m hexp Dᵢ hB π)
    (blockCoverLift B κ H c σ m) (coveredLeviBlockPowerTensor_conj B e σ he D ε κ H c m hexp Dᵢ hB π)
    τ.obj.representation hτ τ'.obj.representation (SmoothRep.hom f) hf (SmoothRep.hom f') hf'

end Langlands.KazhdanPatterson
