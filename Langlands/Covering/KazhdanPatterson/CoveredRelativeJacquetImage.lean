import Langlands.Covering.KazhdanPatterson.BlockCoverPowerCoordinates
import Langlands.Covering.KazhdanPatterson.BlockTensorTransfer
import Langlands.Representation.Clifford.RestrictedImageSpan
import Langlands.Representation.Clifford.SpanningImageQuotient
import Langlands.Representation.CyclicRestriction
import Langlands.Representation.Jacquet.GroupHomTransport
import Langlands.Representation.Jacquet.RestrictedIntertwiner
import Langlands.Representation.Jacquet.RelativeTensorImage
import Langlands.Representation.Tensor.JacquetAction
import Langlands.Covering.KazhdanPatterson.RefinedCoverModulus

/-! # The image of the block tensor on relative Jacquet coinvariants -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id _) (B.leviEmbedding F))
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)

/-- A nonzero linear map stays nonzero after composing with a linear equivalence. -/
private theorem linearEquiv_comp_ne_zero {R M N P : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (e : N ≃ₗ[R] P) {r : M →ₗ[R] N} (hr : r ≠ 0) : e.toLinearMap.comp r ≠ 0 := by
  intro h
  apply hr
  ext v
  have hv := LinearMap.congr_fun h v
  rw [LinearMap.comp_apply, LinearMap.zero_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.map_eq_zero_iff] at hv
  rw [hv, LinearMap.zero_apply]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every `n`-th root of unity has order dividing `n`. -/
private theorem coefficient_pow (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property

set_option quotPrecheck false
set_option maxHeartbeats 1000000

local notation "hA" => (coefficient_pow (F := F) (n := n))
local notation "Cᵢ" => fun i => twistedBlockCocycle B κ H c i
local notation "U" => blockCoverRefinedRadical B S n hn hA κ H c
local notation "N" => blockCoverPowerSubgroup B n κ H c
local notation "N₀" => coveredLeviPowerSubgroup B n σ
local notation "R" => refinedCoveredRadical B S n hn hA σ
local notation "P" => blockCoverPowerProjection B n hA κ H c σ m hB

variable (π : ∀ i : Fin B.length,
    letI : TopologicalSpace (((fun i => twistedBlockCocycle B κ H c i)) i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{u, u, u} (inl (((fun i => twistedBlockCocycle B κ H c i)) i)) ε)
  (τ : letI : TopologicalSpace σ.Extension := D.topology
    GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B σ) ε)

local notation "E" => coveredLeviBlockPowerTensor B n σ hn D ε κ H c m hA Dᵢ hB π
local notation "A" => FiniteTensor.external (fun i => (π i).obj.representation)
local notation "τ₀" => (coveredLeviPowerRestriction B n σ D ε).obj τ

/-- Reading a determinant-power tensor map on the product of block covers
gives an intertwiner from the restriction of the full external tensor. -/
def blockPowerRestrictedIntertwiner
    (f : letI : TopologicalSpace σ.Extension := D.topology; (E).obj ⟶ (τ₀).obj) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    IntertwiningMap ((A).comp (N).subtype) (τ.obj.representation.comp ((N₀).subtype.comp P)) := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  refine ⟨(SmoothRep.hom f).toLinearMap, fun x => ?_⟩
  have hx := coveredLeviBlockPowerTensor_apply B n σ hn D ε κ H c m hA Dᵢ hB π
    (blockCoverPowerCoordinates B n κ H c x)
  change (E).obj.representation (P x) = A x.val at hx
  change (SmoothRep.hom f).toLinearMap ∘ₗ A x.val =
    τ.obj.representation (P x).val ∘ₗ (SmoothRep.hom f).toLinearMap
  rw [← hx]
  exact (SmoothRep.hom f).isIntertwining' (P x)

local notation "hUN" => blockCoverRefinedRadical_le_power B S n hn hA κ H c
local notation "pU" => ((N₀).subtype.comp P).comp (Subgroup.inclusion hUN)
local notation "hpU" => range_blockCoverPowerProjection_refinedRadical B S n hn hA κ H c σ m hB

/-- Reassociating the pullback of the ambient representation along the
product projection restricted to the product radical. -/
def blockTensorCoinvariantReassoc :
    letI : TopologicalSpace σ.Extension := D.topology
    Representation.Coinvariants ((τ.obj.representation.comp ((N₀).subtype.comp P)).comp
      (Subgroup.inclusion hUN)) ≃ₗ[ℂ] Representation.Coinvariants (τ.obj.representation.comp pU) :=
  letI : TopologicalSpace σ.Extension := D.topology
  Submodule.quotEquivOfEq _ _
    (congrArg Representation.Coinvariants.ker (MonoidHom.comp_assoc _ _ _))

/-- The map from the product radical coinvariants to the actual covered
relative coinvariants sends each representative to its tensor image. -/
def blockTensorRelativeCoinvariantMap
    (f : letI : TopologicalSpace σ.Extension := D.topology; (E).obj ⟶ (τ₀).obj) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    Jacquet.Coinvariants A U →ₗ[ℂ] Jacquet.Coinvariants τ.obj.representation R := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  let g := blockPowerRestrictedIntertwiner B σ D hn ε κ H c m Dᵢ hB π τ f
  let h := Jacquet.restrictedCoinvariantMap hUN g
  exact ((blockTensorCoinvariantReassoc B S σ D hn ε κ H c m hB τ).trans
    (Jacquet.coinvariantsOfRangeEquiv pU τ.obj.representation R hpU)).toLinearMap.comp h

@[simp]
theorem blockTensorRelativeCoinvariantMap_mk
    (f : letI : TopologicalSpace σ.Extension := D.topology; (E).obj ⟶ (τ₀).obj)
    (w : letI : TopologicalSpace σ.Extension := D.topology; (E).obj) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ f
      (Jacquet.mk A U w) =
    Jacquet.mk τ.obj.representation R (SmoothRep.hom f w) := rfl

/-- A power tensor map with a nonzero value gives a nonzero restricted
intertwiner. -/
theorem blockPowerRestrictedIntertwiner_ne_zero
    (f : letI : TopologicalSpace σ.Extension := D.topology; (E).obj ⟶ (τ₀).obj)
    (hf : letI := D.topology; ∃ w, SmoothRep.hom f w ≠ 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    blockPowerRestrictedIntertwiner B σ D hn ε κ H c m Dᵢ hB π τ f ≠ 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  obtain ⟨w, hw⟩ := hf
  intro h
  exact hw (LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap h) w)

include hn in
/-- The irreducible representation pulled back to the product power subgroup
is semisimple. -/
theorem blockPowerPullback_isSemisimple (hτ : letI := D.topology; τ.obj.IsIrreducible) :
    letI : TopologicalSpace σ.Extension := D.topology
    Representation.IsSemisimpleRepresentation
      (τ.obj.representation.comp ((N₀).subtype.comp P)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : NeZero n := ⟨fun h => hn (h ▸ Nat.cast_zero)⟩
  let : (N₀).FiniteIndex := coveredLeviPowerSubgroup_finiteIndex B n σ hn
  exact CyclicRestriction.isSemisimpleRepresentation_comp_of_surjective
    (τ.obj.representation.comp (N₀).subtype) P
    (blockCoverPowerProjection_surjective B n hA κ H c σ m hB)
    (FiniteIndexRestriction.isSemisimpleRepresentation_comp τ.obj.representation N₀ hτ)

include hn in
/-- The external tensor of irreducible block representations is irreducible. -/
theorem blockCoverExternal_isIrreducible
    (hπ : ∀ i, letI := (Dᵢ i).topology; (π i).obj.IsIrreducible) :
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    Representation.IsIrreducible A := by
  let : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  let : NeZero n := ⟨fun h => hn (h ▸ Nat.cast_zero)⟩
  exact isIrreducible_blockCoverExternal B ε κ H c Dᵢ π hπ

include Dᵢ in
/-- Every element of the product of block covers is a normalizer element of
the product radical times a power element. -/
theorem blockCover_normalizer_mul_power (x : ∀ i, ((Cᵢ) i).Extension) :
    ∃ (y : Subgroup.normalizer (U : Set (∀ i, ((Cᵢ) i).Extension))) (z : N),
      x = y.val * z.val :=
  blockCover_exists_normalizer_mul_power B S n hn c κ H Dᵢ x

set_option maxHeartbeats 650000 in
/-- The coinvariant map of the restricted intertwiner is nonzero when the
block tensor has nonzero coinvariants. -/
theorem blockTensorRestrictedCoinvariantMap_ne_zero
    (hπ : ∀ i, letI := (Dᵢ i).topology; (π i).obj.IsIrreducible)
    (hτ : letI := D.topology; τ.obj.IsIrreducible)
    (f : letI : TopologicalSpace σ.Extension := D.topology; (E).obj ⟶ (τ₀).obj)
    (hf : letI := D.topology; ∃ w, SmoothRep.hom f w ≠ 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    Nontrivial (Jacquet.Coinvariants A U) →
    Jacquet.restrictedCoinvariantMap hUN
      (blockPowerRestrictedIntertwiner B σ D hn ε κ H c m Dᵢ hB π τ f) ≠ 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  intro hU
  let : NeZero n := ⟨fun h => hn (h ▸ Nat.cast_zero)⟩
  let : Nontrivial (Jacquet.Coinvariants A U) := hU
  let : (N).FiniteIndex := blockCoverPowerSubgroup_finiteIndex B n κ H c hn
  exact Jacquet.restrictedCoinvariantMap_ne_zero_of_isIrreducible hUN
    (blockCoverExternal_isIrreducible B hn ε κ H c Dᵢ π hπ)
    (blockPowerPullback_isSemisimple B σ D hn ε κ H c m hB τ hτ)
    (blockCover_normalizer_mul_power B S hn κ H c Dᵢ) _
    (blockPowerRestrictedIntertwiner_ne_zero B σ D hn ε κ H c m Dᵢ hB π τ f hf)

/-- The relative coinvariant map is the restricted coinvariant map followed
by the reassociation and the range comparison. -/
theorem blockTensorRelativeCoinvariantMap_eq
    (f : letI : TopologicalSpace σ.Extension := D.topology; (E).obj ⟶ (τ₀).obj) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ f =
      ((blockTensorCoinvariantReassoc B S σ D hn ε κ H c m hB τ).trans
        (Jacquet.coinvariantsOfRangeEquiv pU τ.obj.representation R hpU)).toLinearMap.comp
        (Jacquet.restrictedCoinvariantMap hUN
          (blockPowerRestrictedIntertwiner B σ D hn ε κ H c m Dᵢ hB π τ f)) := rfl

/-- The relative coinvariant map of a nonzero power tensor map is nonzero
if the block tensor has nonzero coinvariants. -/
theorem blockTensorRelativeCoinvariantMap_ne_zero
    (hπ : ∀ i, letI := (Dᵢ i).topology; (π i).obj.IsIrreducible)
    (hτ : letI := D.topology; τ.obj.IsIrreducible)
    (f : letI : TopologicalSpace σ.Extension := D.topology; (E).obj ⟶ (τ₀).obj)
    (hf : letI := D.topology; ∃ w, SmoothRep.hom f w ≠ 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    Nontrivial (Jacquet.Coinvariants A U) →
    blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ f ≠ 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  intro hU
  rw [blockTensorRelativeCoinvariantMap_eq]
  exact linearEquiv_comp_ne_zero _
    (blockTensorRestrictedCoinvariantMap_ne_zero B S σ D hn ε κ H c m Dᵢ hB π τ hπ hτ f hf hU)

local notation "L" => (leviPreimage (B.flatten S) σ).subgroupOf (leviPreimage B σ)

/-- The fine Levi translates of the image of the product radical
coinvariants span the whole relative Jacquet representation. -/
theorem span_blockTensorRelativeCoinvariantMap
    (hτ : letI := D.topology; τ.obj.IsIrreducible)
    (f : letI : TopologicalSpace σ.Extension := D.topology; (E).obj ⟶ (τ₀).obj)
    (hf : letI := D.topology; ∃ w, SmoothRep.hom f w ≠ 0)
    (hL : L ≤ Subgroup.normalizer R) (χ : L →* ℂˣ) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    Submodule.span ℂ (Set.range fun t : L × Jacquet.Coinvariants A U =>
      Jacquet.characterTwistedAction τ.obj.representation R L hL χ t.1
        (blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ f t.2)) = ⊤ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  have hfactor (g : leviPreimage B σ) : ∃ (l : L) (z : N₀), g = l.val * z.val := by
    obtain ⟨l, z, hl, hh⟩ := exists_mul_coveredLeviPowerSubgroup σ n B (B.flatten S) g
    exact ⟨⟨l, hl⟩, z, hh⟩
  have hf' : SmoothRep.hom f ≠ 0 := by
    obtain ⟨w, hw⟩ := hf
    intro he
    exact hw (congrArg (fun t => t w) he)
  have hspan := FiniteIndexRestriction.span_subgroup_translate_range_eq_top hτ hfactor (SmoothRep.hom f) hf'
  exact Jacquet.span_normalizedJacquet_translate_range_eq_top hL χ
    (SmoothRep.hom f).toLinearMap _
    (Jacquet.mk A U) (blockTensorRelativeCoinvariantMap_mk B S σ D hn ε κ H c m Dᵢ hB π τ f) hspan

local notation "Mᵢ" => fun i => leviPreimage (S i) ((Cᵢ) i)
local notation "Uᵢ" => fun i => (blockRadicalSection n hn hA (S i) ((Cᵢ) i)).val.range
local notation "M" => Subgroup.pi Set.univ Mᵢ
local notation "Q" => (N).subgroupOf M

private def refinedPowerToBlockPower : Q →* N :=
  ((M).subtype.comp (Q).subtype).codRestrict N (fun x => x.property)

/-- The product of refined Levi elements with power determinants in the
coarse blocks maps to the covered fine Levi. -/
def refinedPowerToFineLevi : Q →* L :=
  ((N₀).subtype.comp ((P).comp (refinedPowerToBlockPower B S κ H c))).codRestrict L (fun x => by
    let y := blockCoverPowerCoordinates B n κ H c (refinedPowerToBlockPower B S κ H c x)
    exact coarsePowerProjection_mem_refinedLevi B S σ κ H c m hB y
      (fun i => x.val.property i (Set.mem_univ _)))

include Dᵢ in
/-- Each covered inner Levi normalizes its split radical. -/
theorem innerLevi_le_normalizer (i : Fin B.length) : Mᵢ i ≤ Subgroup.normalizer (Uᵢ i) := by
  let : TopologicalSpace ((Cᵢ) i).Extension := (Dᵢ i).topology
  exact (kpParabolicTriple ((Cᵢ) i) (Dᵢ i) hn (S i)).isSemidirectDecomposition.levi_le_normalizer

/-- The lift of an inner Levi tuple to the actual covered fine Levi. -/
def fineBlockCoverLift (w : M) : L :=
  ⟨blockCoverLift B κ H c σ m w.val,
    blockCoverLift_mem_refinedLevi B S σ κ H c m w.val (fun i => w.property i (Set.mem_univ _))⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- On power tuples the fine Levi lift agrees with the power presentation. -/
theorem refinedPowerToFineLevi_eq_fineBlockCoverLift (w : Q) :
    refinedPowerToFineLevi B S σ κ H c m hB w = fineBlockCoverLift B S σ κ H c m w.val := rfl

/-- Conjugating both sides of the power tensor map by a tuple of fine Levi
elements gives another power tensor map. -/
def blockTensorPowerTranslate
    (f : letI : TopologicalSpace σ.Extension := D.topology; (E).obj ⟶ (τ₀).obj) (w : M) :
    letI : TopologicalSpace σ.Extension := D.topology
    (E).obj ⟶ (τ₀).obj := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  exact SmoothRep.ofHom (Clifford.translateIntertwiner N₀ A (E).obj.representation τ.obj.representation
    (SmoothRep.hom f) w.val (fineBlockCoverLift B S σ κ H c m w).val
    (coveredLeviBlockPowerTensor_conj B n σ hn D ε κ H c m hA Dᵢ hB π w.val))

@[simp]
theorem blockTensorPowerTranslate_apply
    (f : letI : TopologicalSpace σ.Extension := D.topology; (E).obj ⟶ (τ₀).obj) (w : M)
    (x : letI : TopologicalSpace σ.Extension := D.topology; (E).obj) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    SmoothRep.hom (blockTensorPowerTranslate B S σ D hn ε κ H c m Dᵢ hB π τ f w) x =
      τ.obj.representation (fineBlockCoverLift B S σ κ H c m w).val
        (SmoothRep.hom f (A w.val⁻¹ x)) := rfl

section Normalization

variable (f : letI : TopologicalSpace σ.Extension := D.topology; ((coveredLeviBlockPowerTensor B n σ hn D ε κ H c m ((coefficient_pow (F := F) (n := n))) Dᵢ hB π)).obj ⟶ (((coveredLeviPowerRestriction B n σ D ε).obj τ)).obj)
  (hL : ((leviPreimage (B.flatten S) σ).subgroupOf (leviPreimage B σ)) ≤ Subgroup.normalizer (refinedCoveredRadical B S n hn ((coefficient_pow (F := F) (n := n))) σ))
  (χ : ((leviPreimage (B.flatten S) σ).subgroupOf (leviPreimage B σ)) →* ℂˣ) (χᵢ : ∀ i, (fun i => leviPreimage (S i) (((fun i => twistedBlockCocycle B κ H c i)) i)) i →* ℂˣ)
  (hχ : ∀ x : (((blockCoverPowerSubgroup B n κ H c)).subgroupOf (Subgroup.pi Set.univ (fun i => leviPreimage (S i) (((fun i => twistedBlockCocycle B κ H c i)) i)))), χ (refinedPowerToFineLevi B S σ κ H c m hB x) =
    FiniteTensor.productCharacter (fun i => leviPreimage (S i) (((fun i => twistedBlockCocycle B κ H c i)) i)) χᵢ x.val)

/-- The product Jacquet action is irreducible when the block inputs and
their normalized Jacquet representations are irreducible. The factor
Jacquet spaces have countable dimension since they are quotients. -/
theorem isIrreducible_innerJacquetTensor
    (hπ : ∀ i, letI := (Dᵢ i).topology; (π i).obj.IsIrreducible)
    (hJac : ∀ i, letI := (Dᵢ i).topology;
      (Jacquet.characterTwistedAction (π i).obj.representation (Uᵢ i) (Mᵢ i)
        (innerLevi_le_normalizer B S hn κ H c Dᵢ i) (χᵢ i)).IsIrreducible) :
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    (Jacquet.characterTwistedAction A U M
      (FiniteTensor.productSubgroup_le_normalizer Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ))
      (FiniteTensor.productCharacter Mᵢ χᵢ)).IsIrreducible := by
  let : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  let : NeZero n := ⟨fun h => hn (h ▸ Nat.cast_zero)⟩
  let J (i : Fin B.length) := Jacquet.characterTwistedAction (π i).obj.representation (Uᵢ i) (Mᵢ i)
    (innerLevi_le_normalizer B S hn κ H c Dᵢ i) (χᵢ i)
  let : ∀ i, (J i).IsIrreducible := hJac
  have hExt : (FiniteTensor.external J).IsIrreducible := by
    apply FiniteTensor.isIrreducible_external
    intro i φ
    have hRank := localSplit_rank_le_aleph0 ((Cᵢ) i) (Dᵢ i)
      (π i).obj.representation (π i).obj.isSmooth (hπ i)
    have hRank' := (Jacquet.mk (π i).obj.representation (Uᵢ i)).rank_le_of_surjective
      (Jacquet.mk_surjective _ _)
    exact (countableDimensionalSchur (J i) (hRank'.trans hRank) (hJac i) φ).exists
  let eqv := FiniteTensor.productJacquetActionEquiv (fun i => (π i).obj.representation)
    Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ) χᵢ
  apply Clifford.isIrreducible_of_equiv eqv.symm
  apply CuspidalSupport.isIrreducible_comp_of_surjective _ _ (hρ := hExt)
  intro x
  exact ⟨⟨fun i => (x i).val, fun i _ => (x i).property⟩, rfl⟩

local notation "hMU" => FiniteTensor.productSubgroup_le_normalizer Uᵢ Mᵢ
  (innerLevi_le_normalizer B S hn κ H c Dᵢ)
local notation "χP" => FiniteTensor.productCharacter Mᵢ χᵢ
local notation "pF" => refinedPowerToFineLevi B S σ κ H c m hB
local notation "qF" => blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ f

/-- Every class in the product radical coinvariants is represented by a vector
of the power tensor. -/
theorem blockTensor_mk_surjective
    (x : letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
      Jacquet.Coinvariants A U) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    ∃ w : (E).obj, Jacquet.mk A U w = x := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  exact Jacquet.mk_surjective A U x

/-- On a power tuple of inner Levi elements, the power tensor map carries the
external action to the action of the corresponding fine Levi element. -/
theorem blockPowerTensor_apply_fineLevi (x : Q)
    (w : letI : TopologicalSpace σ.Extension := D.topology; (E).obj) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    SmoothRep.hom f (A x.val.val w) =
      τ.obj.representation (refinedPowerToFineLevi B S σ κ H c m hB x).val
        (SmoothRep.hom f w) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  exact LinearMap.congr_fun
    ((blockPowerRestrictedIntertwiner B σ D hn ε κ H c m Dᵢ hB π τ f).isIntertwining'
      (refinedPowerToBlockPower B S κ H c x)) w

include hχ in
/-- The relative coinvariant map intertwines the normalized actions on a
class of a vector. -/
theorem blockTensorRelativeCoinvariantMap_twisted (x : Q)
    (w : letI : TopologicalSpace σ.Extension := D.topology; (E).obj) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ f
      (Jacquet.characterTwistedAction A U M
        (FiniteTensor.productSubgroup_le_normalizer Uᵢ Mᵢ
          (innerLevi_le_normalizer B S hn κ H c Dᵢ))
        (FiniteTensor.productCharacter Mᵢ χᵢ) x.val (Jacquet.mk A U w)) =
      Jacquet.characterTwistedAction τ.obj.representation R L hL χ
        (refinedPowerToFineLevi B S σ κ H c m hB x)
        (blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ f
          (Jacquet.mk A U w)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  have h1 := Jacquet.characterTwistedAction_mk A U M hMU χP x.val w
  have h2 := blockTensorRelativeCoinvariantMap_mk B S σ D hn ε κ H c m Dᵢ hB π τ f
    (A x.val.val w)
  have h3 := blockTensorRelativeCoinvariantMap_mk B S σ D hn ε κ H c m Dᵢ hB π τ f w
  have h4 := blockPowerTensor_apply_fineLevi B S σ D hn ε κ H c m Dᵢ hB π τ f x w
  have h5 := Jacquet.characterTwistedAction_mk τ.obj.representation R L hL χ (pF x)
    (SmoothRep.hom f w)
  have h6 : ((χ (pF x) : ℂˣ) : ℂ) = ((χP x.val : ℂˣ) : ℂ) := congrArg Units.val (hχ x)
  calc qF (Jacquet.characterTwistedAction A U M hMU χP x.val (Jacquet.mk A U w))
      = qF (((χP x.val : ℂˣ) : ℂ) • Jacquet.mk A U (A x.val.val w)) := congrArg qF h1
    _ = ((χP x.val : ℂˣ) : ℂ) • qF (Jacquet.mk A U (A x.val.val w)) := map_smul (qF) _ _
    _ = ((χP x.val : ℂˣ) : ℂ) •
          Jacquet.mk τ.obj.representation R (SmoothRep.hom f (A x.val.val w)) :=
        congrArg (((χP x.val : ℂˣ) : ℂ) • ·) h2
    _ = ((χP x.val : ℂˣ) : ℂ) • Jacquet.mk τ.obj.representation R
          (τ.obj.representation (pF x).val (SmoothRep.hom f w)) :=
        congrArg (fun z => ((χP x.val : ℂˣ) : ℂ) • Jacquet.mk τ.obj.representation R z) h4
    _ = ((χ (pF x) : ℂˣ) : ℂ) • Jacquet.mk τ.obj.representation R
          (τ.obj.representation (pF x).val (SmoothRep.hom f w)) :=
        congrArg (· • Jacquet.mk τ.obj.representation R
          (τ.obj.representation (pF x).val (SmoothRep.hom f w))) h6.symm
    _ = Jacquet.characterTwistedAction τ.obj.representation R L hL χ (pF x)
          (Jacquet.mk τ.obj.representation R (SmoothRep.hom f w)) := h5.symm
    _ = Jacquet.characterTwistedAction τ.obj.representation R L hL χ (pF x)
          (qF (Jacquet.mk A U w)) :=
        congrArg (Jacquet.characterTwistedAction τ.obj.representation R L hL χ (pF x)) h3.symm

include hχ in
/-- The relative coinvariant map intertwines the normalized actions,
in the form required for an intertwining map. -/
theorem blockTensorRelativeCoinvariantMap_isIntertwining (x : Q)
    (v : letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
      Jacquet.Coinvariants A U) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    qF (((Jacquet.characterTwistedAction A U M hMU χP).comp (Q).subtype) x v) =
      ((Jacquet.characterTwistedAction τ.obj.representation R L hL χ).comp pF) x (qF v) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  have key : (qF).comp (((Jacquet.characterTwistedAction A U M hMU χP).comp (Q).subtype) x) =
      (((Jacquet.characterTwistedAction τ.obj.representation R L hL χ).comp pF) x).comp (qF) := by
    apply Representation.Coinvariants.hom_ext
    apply LinearMap.ext
    intro w
    exact (congrArg (qF) (LinearMap.congr_fun
        (MonoidHom.comp_apply (Jacquet.characterTwistedAction A U M hMU χP) (Q).subtype x)
        (Jacquet.mk A U w))).trans
      ((blockTensorRelativeCoinvariantMap_twisted B S σ D hn ε κ H c m Dᵢ hB π τ f hL χ χᵢ hχ
        x w).trans
      (LinearMap.congr_fun
        (MonoidHom.comp_apply (Jacquet.characterTwistedAction τ.obj.representation R L hL χ)
          (pF) x) ((qF) (Jacquet.mk A U w))).symm)
  exact LinearMap.congr_fun key v

include f hχ in
/-- The relative coinvariant map intertwines the normalized actions on the
power subgroup of the product of the inner Levis. -/
def blockTensorRelativeJacquetIntertwiner :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    IntertwiningMap
      ((Jacquet.characterTwistedAction A U M
        (FiniteTensor.productSubgroup_le_normalizer Uᵢ Mᵢ
          (innerLevi_le_normalizer B S hn κ H c Dᵢ))
        (FiniteTensor.productCharacter Mᵢ χᵢ)).comp (Q).subtype)
      ((Jacquet.characterTwistedAction τ.obj.representation R L hL χ).comp
        (refinedPowerToFineLevi B S σ κ H c m hB)) := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  exact LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (qF)
    (blockTensorRelativeCoinvariantMap_isIntertwining B S σ D hn ε κ H c m Dᵢ hB π τ f hL χ χᵢ hχ)

set_option maxHeartbeats 650000 in
include hχ in
/-- Via the tensor isomorphism for coinvariants, the external tensor of the
normalized inner Jacquet modules maps to the normalized relative Jacquet
module on this same group. -/
def innerJacquetTensorIntertwiner :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    IntertwiningMap
      ((FiniteTensor.external (fun i => Jacquet.characterTwistedAction (π i).obj.representation
        (Uᵢ i) (Mᵢ i) (innerLevi_le_normalizer B S hn κ H c Dᵢ i) (χᵢ i))).comp
        ((FiniteTensor.productSubgroupCoordinates Mᵢ).comp (Q).subtype))
      ((Jacquet.characterTwistedAction τ.obj.representation R L hL χ).comp
        (refinedPowerToFineLevi B S σ κ H c m hB)) := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  let eqv := FiniteTensor.productJacquetActionEquiv (fun i => (π i).obj.representation)
    Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ) χᵢ
  exact (blockTensorRelativeJacquetIntertwiner B S σ D hn ε κ H c m Dᵢ hB π τ f hL χ χᵢ hχ).comp
    ⟨eqv.symm.toLinearEquiv.toLinearMap, fun x => eqv.symm.isIntertwining' x.val⟩

set_option maxHeartbeats 650000 in
include hχ in
/-- A central element of the fine Levi that lifts a scalar operator on
the product Jacquet module has the same scalar action on the relative
Jacquet module. -/
theorem relativeJacquet_smul_of_productJacquet_smul
    (hτ : letI := D.topology; τ.obj.IsIrreducible)
    (hf : letI := D.topology; ∃ w, SmoothRep.hom f w ≠ 0)
    (x : Q) (hx : refinedPowerToFineLevi B S σ κ H c m hB x ∈ Subgroup.center L)
    (a : ℂ)
    (ha : letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
      ∀ v, Jacquet.characterTwistedAction A U M
        (FiniteTensor.productSubgroup_le_normalizer Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ))
        (FiniteTensor.productCharacter Mᵢ χᵢ) x.val v = a • v) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ v, Jacquet.characterTwistedAction τ.obj.representation R L hL χ
      (refinedPowerToFineLevi B S σ κ H c m hB x) v = a • v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  let q := blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ f
  let y := refinedPowerToFineLevi B S σ κ H c m hB x
  let T' := blockTensorRelativeJacquetIntertwiner B S σ D hn ε κ H c m Dᵢ hB π τ f hL χ χᵢ hχ
  let β := Jacquet.characterTwistedAction τ.obj.representation R L hL χ
  intro v
  apply Clifford.smul_of_central_of_spanning_image (ρ := β) q ⟨y, hx⟩ a
    (span_blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ hτ f hf hL χ)
  intro w
  exact ((LinearMap.congr_fun (MonoidHom.comp_apply β (pF) x) (q w)).symm.trans
    (blockTensorRelativeCoinvariantMap_isIntertwining B S σ D hn ε κ H c m Dᵢ hB π τ f hL χ χᵢ hχ
      x w).symm).trans
    ((congrArg q ((LinearMap.congr_fun
      (MonoidHom.comp_apply (Jacquet.characterTwistedAction A U M hMU χP) (Q).subtype x) w).trans
        (ha w))).trans (map_smul q a w))

/-- On coinvariants, translating the original tensor map is the same as
translating the source and target by the two normalized Levi actions.
The normalizing factors cancel because the two moduli agree. -/
theorem blockTensorRelativeCoinvariantMap_translate
    (w : M)
    (hχw : χ (fineBlockCoverLift B S σ κ H c m w) = FiniteTensor.productCharacter Mᵢ χᵢ w)
    (x : letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
      Jacquet.Coinvariants A U) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ
        (blockTensorPowerTranslate B S σ D hn ε κ H c m Dᵢ hB π τ f w) x =
      Jacquet.characterTwistedAction τ.obj.representation R L hL χ
        (fineBlockCoverLift B S σ κ H c m w)
        (blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ f
          (Jacquet.characterTwistedAction A U M
            (FiniteTensor.productSubgroup_le_normalizer Uᵢ Mᵢ
              (innerLevi_le_normalizer B S hn κ H c Dᵢ))
            (FiniteTensor.productCharacter Mᵢ χᵢ) w⁻¹ x)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  let lw0 := fineBlockCoverLift B S σ κ H c m w
  have key : (blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ
        (blockTensorPowerTranslate B S σ D hn ε κ H c m Dᵢ hB π τ f w)).comp (Jacquet.mk A U) =
      ((Jacquet.characterTwistedAction τ.obj.representation R L hL χ lw0).comp ((qF).comp
        (Jacquet.characterTwistedAction A U M hMU χP w⁻¹))).comp (Jacquet.mk A U) := by
    apply LinearMap.ext
    intro v
    let lw := fineBlockCoverLift B S σ κ H c m w
    let Tτ := Jacquet.characterTwistedAction τ.obj.representation R L hL χ
    let Z := Jacquet.mk τ.obj.representation R
      (τ.obj.representation lw.val (SmoothRep.hom f (A (↑(w⁻¹) : ∀ i, ((Cᵢ) i).Extension) v)))
    have h1 := blockTensorRelativeCoinvariantMap_mk B S σ D hn ε κ H c m Dᵢ hB π τ
      (blockTensorPowerTranslate B S σ D hn ε κ H c m Dᵢ hB π τ f w) v
    have h2 := blockTensorPowerTranslate_apply B S σ D hn ε κ H c m Dᵢ hB π τ f w v
    have h3 := Jacquet.characterTwistedAction_mk A U M hMU χP w⁻¹ v
    have h4 := blockTensorRelativeCoinvariantMap_mk B S σ D hn ε κ H c m Dᵢ hB π τ f
      (A (↑(w⁻¹) : ∀ i, ((Cᵢ) i).Extension) v)
    have h5 := Jacquet.characterTwistedAction_mk τ.obj.representation R L hL χ lw
      (SmoothRep.hom f (A (↑(w⁻¹) : ∀ i, ((Cᵢ) i).Extension) v))
    have hs : ((χP w⁻¹ : ℂˣ) : ℂ) * ((χ lw : ℂˣ) : ℂ) = 1 := by
      rw [hχw, ← Units.val_mul, map_inv, inv_mul_cancel, Units.val_one]
    calc blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ
            (blockTensorPowerTranslate B S σ D hn ε κ H c m Dᵢ hB π τ f w) (Jacquet.mk A U v)
          = Jacquet.mk τ.obj.representation R (SmoothRep.hom
              (blockTensorPowerTranslate B S σ D hn ε κ H c m Dᵢ hB π τ f w) v) := h1
        _ = Z := congrArg (Jacquet.mk τ.obj.representation R) h2
        _ = (((χP w⁻¹ : ℂˣ) : ℂ) * ((χ lw : ℂˣ) : ℂ)) • Z := by rw [hs, one_smul]
        _ = ((χP w⁻¹ : ℂˣ) : ℂ) • (((χ lw : ℂˣ) : ℂ) • Z) := mul_smul _ _ _
        _ = ((χP w⁻¹ : ℂˣ) : ℂ) • Tτ lw (Jacquet.mk τ.obj.representation R
              (SmoothRep.hom f (A (↑(w⁻¹) : ∀ i, ((Cᵢ) i).Extension) v))) :=
            congrArg (((χP w⁻¹ : ℂˣ) : ℂ) • ·) h5.symm
        _ = Tτ lw (((χP w⁻¹ : ℂˣ) : ℂ) • Jacquet.mk τ.obj.representation R
              (SmoothRep.hom f (A (↑(w⁻¹) : ∀ i, ((Cᵢ) i).Extension) v))) := (map_smul _ _ _).symm
        _ = Tτ lw (((χP w⁻¹ : ℂˣ) : ℂ) • qF (Jacquet.mk A U
              (A (↑(w⁻¹) : ∀ i, ((Cᵢ) i).Extension) v))) :=
            congrArg (fun z => Tτ lw (((χP w⁻¹ : ℂˣ) : ℂ) • z)) h4.symm
        _ = Tτ lw (qF (((χP w⁻¹ : ℂˣ) : ℂ) • Jacquet.mk A U
              (A (↑(w⁻¹) : ∀ i, ((Cᵢ) i).Extension) v))) :=
            congrArg (Tτ lw) (map_smul (qF) _ _).symm
        _ = Tτ lw (qF (Jacquet.characterTwistedAction A U M hMU χP w⁻¹ (Jacquet.mk A U v))) :=
            congrArg (fun z => Tτ lw (qF z)) h3.symm
  exact LinearMap.congr_fun (Representation.Coinvariants.hom_ext key) x

/-- A nonzero quotient of the relative Jacquet representation is detected
on any nonzero source vector after translating the original tensor map.
The source is the external tensor of the normalized inner Jacquet
modules, read on the product of the inner Levis. -/
theorem exists_blockTensorPowerTranslate_ne_zero
    (hχall : ∀ w : M, χ (fineBlockCoverLift B S σ κ H c m w) = FiniteTensor.productCharacter Mᵢ χᵢ w)
    {X : Type u} [AddCommGroup X] [Module ℂ X] (ξ : Representation ℂ L X)
    (q : letI : TopologicalSpace σ.Extension := D.topology
      IntertwiningMap (Jacquet.characterTwistedAction τ.obj.representation R L hL χ) ξ)
    (hsource : letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
      (Jacquet.characterTwistedAction A U M
        (FiniteTensor.productSubgroup_le_normalizer Uᵢ Mᵢ
          (innerLevi_le_normalizer B S hn κ H c Dᵢ))
        (FiniteTensor.productCharacter Mᵢ χᵢ)).IsIrreducible)
    (hq : letI : TopologicalSpace σ.Extension := D.topology
      letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
      q.toLinearMap.comp (blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ f) ≠ 0)
    (x : letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
      Jacquet.Coinvariants A U)
    (hx : letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
      x ≠ 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
    ∃ w : M, q (blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ
      (blockTensorPowerTranslate B S σ D hn ε κ H c m Dᵢ hB π τ f w) x) ≠ 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace ((Cᵢ) i).Extension := fun i => (Dᵢ i).topology
  let A' := Jacquet.characterTwistedAction A U M
    (FiniteTensor.productSubgroup_le_normalizer Uᵢ Mᵢ
      (innerLevi_le_normalizer B S hn κ H c Dᵢ))
    (FiniteTensor.productCharacter Mᵢ χᵢ)
  let q' := q.toLinearMap.comp (blockTensorRelativeCoinvariantMap B S σ D hn ε κ H c m Dᵢ hB π τ f)
  have hsome : ∃ w : M, q' (A' w x) ≠ 0 := by
    by_contra! h
    have hS : Submodule.span ℂ (Set.range fun w : M => A' w x) ≤ q'.ker :=
      Submodule.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact h w)
    rw [FiniteIndexRestriction.span_orbit_eq_top A' hsource hx, top_le_iff] at hS
    exact hq (LinearMap.ker_eq_top.mp hS)
  obtain ⟨w, hw⟩ := hsome
  refine ⟨w⁻¹, ?_⟩
  intro hz
  apply hw
  let l := fineBlockCoverLift B S σ κ H c m w⁻¹
  let z := qF (Jacquet.characterTwistedAction A U M hMU χP w⁻¹⁻¹ x)
  have e1 := blockTensorRelativeCoinvariantMap_translate B S σ D hn ε κ H c m Dᵢ hB π τ f
    hL χ χᵢ w⁻¹ (hχall _) x
  have e2 : q (Jacquet.characterTwistedAction τ.obj.representation R L hL χ l z) = ξ l (q z) :=
    LinearMap.congr_fun (q.isIntertwining' l) z
  have e3 : ξ l (q z) = 0 := e2.symm.trans ((congrArg q e1).symm.trans hz)
  have e4 : q z = 0 := by
    have h := congrArg (ξ l⁻¹) e3
    rwa [Representation.inv_self_apply, map_zero] at h
  exact (congrArg (fun g => q (qF (Jacquet.characterTwistedAction A U M hMU χP g x)))
    (inv_inv w)).symm.trans e4

end Normalization

end Langlands.KazhdanPatterson
