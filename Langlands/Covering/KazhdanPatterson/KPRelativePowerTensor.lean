import Langlands.Covering.KazhdanPatterson.CoveredLeviCentralExtension
import Langlands.Covering.KazhdanPatterson.SpecialPairRestriction
import Langlands.Representation.Geometric.RefinementSolomonCoefficients

/-! # The central product on a relative determinant-power subgroup -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement refinedLevi mem_refinedLevi refinedLevi_map_leviEmbedding)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe uF uA uV

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (S : BlockRefinement B) (e : ℕ)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F))
  (hexp : ∀ a : A, a ^ e = 1) (hB : 0 < B.length)

/-- The intersection of the covered fine Levi of the `i`th coarse block with the
covered determinant-power subgroup of that block, as a subgroup of the latter. -/
abbrev relativeFactorLevi (i : Fin B.length) : Subgroup (powerFactorPreimage B e κ H c i) :=
  Subgroup.subgroupOf (leviPreimage (S i) (twistedBlockCocycle B κ H c i))
    (powerFactorPreimage B e κ H c i)

/-- The intersection of the covered fine Levi with the covered blockwise
determinant-power subgroup of the coarse Levi, as a subgroup of the latter. -/
abbrev relativeAmbientLevi : Subgroup (powerLeviPreimage B e σ) :=
  Subgroup.subgroupOf (leviPreimage (B.flatten S) σ) (powerLeviPreimage B e σ)

/-- In the ambient power presentation, membership in the refined Levi is
equivalent to membership in each of the separate refined Levis. -/
theorem mem_relativeAmbientLevi_projection_iff (x : ∀ i, powerFactorPreimage B e κ H c i) :
    (localAmbientPowerPresentation B e κ H c σ m hexp hB).projection x ∈
        relativeAmbientLevi B S e σ ↔
      ∀ i, x i ∈ relativeFactorLevi B S e κ H c i := by
  let g : B.Levi F := fun i => projection (twistedBlockCocycle B κ H c i) (x i).val
  change B.leviEmbedding F g ∈ (B.flatten S).leviSubgroup F ↔
    ∀ i, g i ∈ (S i).leviSubgroup F
  rw [← refinedLevi_map_leviEmbedding F B S, ← mem_refinedLevi F B S g]
  constructor
  · rintro ⟨g', hg', h⟩
    exact (B.leviEmbedding_injective F h) ▸ hg'
  · intro hg
    exact ⟨g, hg, rfl⟩

/-- The ambient power presentation carries the product of the fine factor Levis
onto the fine Levi of the ambient power subgroup. -/
theorem image_relativeFactorLevi :
    (localAmbientPowerPresentation B e κ H c σ m hexp hB).image
        (relativeFactorLevi B S e κ H c) = relativeAmbientLevi B S e σ := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (mem_relativeAmbientLevi_projection_iff B S e κ H c σ m hexp hB a).mpr
      (fun i => ha i (Set.mem_univ i))
  · intro hx
    obtain ⟨a, rfl⟩ := (localAmbientPowerPresentation B e κ H c σ m hexp hB).surjective x
    exact ⟨a, fun i _ =>
      (mem_relativeAmbientLevi_projection_iff B S e κ H c σ m hexp hB a).mp hx i, rfl⟩

/-- Each fine factor Levi contains the coefficients of its covered power block. -/
theorem powerFactorCoefficientInclusion_range_le (i : Fin B.length) :
    (powerFactorCoefficientInclusion B e κ H c i).range ≤ relativeFactorLevi B S e κ H c i := by
  rintro _ ⟨a, rfl⟩
  exact (leviPreimageCoefficientInclusion (S i) (twistedBlockCocycle B κ H c i) a).property

/-- Restrict the ambient power presentation to the fine Levi on both sides. -/
def relativeBlockPowerCentralProductPresentation :=
  (localAmbientPowerPresentation B e κ H c σ m hexp hB).restrict
    (relativeFactorLevi B S e κ H c) (powerFactorCoefficientInclusion_range_le B S e κ H c)
    (relativeAmbientLevi B S e σ) (image_relativeFactorLevi B S e κ H c σ m hexp hB)

variable {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (ρ : ∀ i, Representation ℂ (powerFactorPreimage B e κ H c i) (V i))
  (ε : FaithfulCoefficientCharacter A)
  (hρ : ∀ i a v, ρ i (powerFactorCoefficientInclusion B e κ H c i a) v = (ε.val a : ℂ) • v)

/-- Restricting the ordinary tensor on the ambient power presentation to the
refined Levi gives the tensor of the restricted actions. -/
theorem centralProductTensorAction_comp_relative :
    (centralProductTensorAction _ _ (localAmbientPowerPresentation B e κ H c σ m hexp hB)
        ρ ε hρ).comp (relativeAmbientLevi B S e σ).subtype =
      centralProductTensorAction _ _
        (relativeBlockPowerCentralProductPresentation B S e κ H c σ m hexp hB)
        (fun i => (ρ i).comp (relativeFactorLevi B S e κ H c i).subtype) ε
        (fun i a v => hρ i a v) := by
  let q := relativeBlockPowerCentralProductPresentation B S e κ H c σ m hexp hB
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := q.surjective x
  refine Eq.trans ?_ (centralProductTensorAction_projection _ _ q _ ε _ y).symm
  exact centralProductTensorAction_projection _ _
    (localAmbientPowerPresentation B e κ H c σ m hexp hB) ρ ε hρ (fun i => (y i).val)

end Langlands.KazhdanPatterson
