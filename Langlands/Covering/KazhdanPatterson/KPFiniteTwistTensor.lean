import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductTwist
import Langlands.Covering.KazhdanPatterson.ParabolicInductionTwist
import Langlands.Representation.Tensor.ProductFiltration

/-! # Finite determinant twists and the restricted block tensor -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u uA v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)

local notation "σᵢ" => twistedBlockCocycle B κ H c

/-- The determinant pullback of a finite character as a smooth character of the cover. -/
def kpDeterminantSmoothCharacter (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ e = 1) :
    letI := D.topology
    Induction.SmoothCharacter ℂ σ.Extension :=
  letI := D.topology
  ⟨kpDeterminantCharacter (projection σ) χ,
    isOpen_ker_kpDeterminantCharacter (projection σ) D.continuous_projection e he χ hχ⟩

/-- This character is trivial on the ambient determinant-power preimage. -/
theorem kpDeterminantSmoothCharacter_eq_one (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ e = 1)
    {g : σ.Extension} (hg : g ∈ determinantPowerPreimage σ e) :
    letI := D.topology
    (kpDeterminantSmoothCharacter e σ he D χ hχ).toMonoidHom g = 1 :=
  MonoidHom.mem_ker.mp (comap_determinantPowerSubgroup_le_ker_kpDeterminantCharacter
    (projection σ) e χ hχ hg)

/-- Apply the same finite character of the determinant to each block. -/
def kpBlockDeterminantTwist
    (π : ∀ i : Fin B.length, letI := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max u uA, v} (inl (σᵢ i)) ε)
    (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ e = 1) (i : Fin B.length) :
    letI := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max u uA, v} (inl (σᵢ i)) ε :=
  letI := (Dᵢ i).topology
  (kpDeterminantTwist (inl (σᵢ i)) (projection (σᵢ i)) (Dᵢ i).continuous_projection
    (projection_inl (σᵢ i)) e he ε χ hχ).obj (π i)

local notation "IsProduct" => IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB
local notation "Tensor" => coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The factor actions of a determinant-power twist agree on the power
subgroups. The resulting block tensors are isomorphic by the identity. -/
def coveredLeviBlockPowerTensorDeterminantTwistIso
    (π : ∀ i : Fin B.length, letI := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max u uA, v} (inl (σᵢ i)) ε)
    (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ e = 1) :
    letI := D.topology
    (Tensor (kpBlockDeterminantTwist B e he ε κ H c Dᵢ π χ hχ)).obj ≅ (Tensor π).obj := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : ∀ i : Fin B.length, TopologicalSpace (σᵢ i).Extension :=
    fun i => (Dᵢ i).topology
  let _ : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  let πχ := kpBlockDeterminantTwist B e he ε κ H c Dᵢ π χ hχ
  let R := blockPowerRestriction B e ε κ H c Dᵢ
  let V := fun i => (R i).obj (π i)
  let Vχ := fun i => (R i).obj (πχ i)
  let ρ (i : Fin B.length) := (V i).obj.representation
  let ρχ (i : Fin B.length) := (Vχ i).obj.representation
  let Eᵢ (i : Fin B.length) : Representation.Equiv (ρχ i) (ρ i) := by
    letI := (Dᵢ i).topology
    apply Representation.Equiv.mk (LinearEquiv.refl ℂ (π i).obj)
    intro x
    apply LinearMap.ext
    intro w
    change (kpDeterminantCharacter (projection (σᵢ i)) χ x.val : ℂ) •
      (π i).obj.representation x.val w = (π i).obj.representation x.val w
    have hx := comap_determinantPowerSubgroup_le_ker_kpDeterminantCharacter
      (projection (σᵢ i)) e χ hχ x.property
    rw [MonoidHom.mem_ker.mp hx, Units.val_one, one_smul]
  let E := FiniteTensorFiltration.externalCongr Eᵢ
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  let j := coveredLeviPowerEquiv B e σ
  refine SmoothRep.mkIso (Representation.Equiv.mk E.toLinearEquiv (fun x => ?_))
  obtain ⟨y, hy⟩ := p.surjective (j.symm x)
  have hx : j (p.projection y) = x := (congrArg j hy).trans (j.apply_symm_apply x)
  rw [← hx]
  change E.toLinearEquiv.toLinearMap ∘ₗ
      (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB Vχ).obj.representation
        (j (p.projection y)) =
    (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj.representation
      (j (p.projection y)) ∘ₗ E.toLinearEquiv.toLinearMap
  rw [coveredLeviPowerTensor_projection, coveredLeviPowerTensor_projection]
  exact E.isIntertwining' y

set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Twisting the blocks by a finite determinant character preserves the block-power
intertwiner condition, with the witness and ambient character fixed. -/
theorem IsGenuineMetaplecticTensorProduct.blockDeterminantTwist_iff
    (π : ∀ i : Fin B.length, letI := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max u uA, v} (inl (σᵢ i)) ε)
    (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ e = 1)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ : letI := D.topology
      GenuineSmoothRep.{uA, max u uA, v} (leviPreimageCoefficientInclusion B σ) ε) :
    IsProduct (kpBlockDeterminantTwist B e he ε κ H c Dᵢ π χ hχ) ω τ ↔ IsProduct π ω τ := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let j := coveredLeviBlockPowerTensorDeterminantTwistIso B e σ he D ε κ H c m hexp Dᵢ hB π χ hχ
  constructor
  · rintro ⟨hi, hω, f, x, hx⟩
    refine ⟨hi, hω, j.inv ≫ f, SmoothRep.hom j.hom x, ?_⟩
    change SmoothRep.hom (j.hom ≫ j.inv ≫ f) x ≠ 0
    rwa [Iso.hom_inv_id_assoc]
  · rintro ⟨hi, hω, f, x, hx⟩
    refine ⟨hi, hω, j.hom ≫ f, SmoothRep.hom j.inv x, ?_⟩
    change SmoothRep.hom (j.inv ≫ j.hom ≫ f) x ≠ 0
    rwa [Iso.inv_hom_id_assoc]

end Langlands.KazhdanPatterson
