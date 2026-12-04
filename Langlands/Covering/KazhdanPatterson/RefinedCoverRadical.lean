import Langlands.BaseChange.RelativeRefinementCoordinates
import Langlands.Covering.KazhdanPatterson.RefinedBlockPowerPresentation
import Langlands.Covering.KazhdanPatterson.ContinuousUnipotentSplittings
import Langlands.Covering.KazhdanPatterson.CoveredLeviPowerIndex
import Langlands.Representation.Classification.SupercuspidalTwist

/-! # The product of refined block radicals in the central cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement refinedUnipotent refinedUnipotent_le_parabolic)
open BaseChange.TwistedLeviPaleyWiener (relParabolic relEmbedding
  mem_relParabolic relParabolic_eq_refinedParabolic mem_relProjection_ker_iff)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

universe u v

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] {r : ℕ} (B : BlockShape r) (S : BlockRefinement B)

private theorem mem_refinedUnipotent_iff_flattened
    (g : B.Levi F) : g ∈ refinedUnipotent F B S ↔
      B.leviEmbedding F g ∈ (B.flatten S).unipotentSubgroup F := by
  constructor
  · intro hg
    have hp : g ∈ relParabolic F B (B.flatten S) :=
      (relParabolic_eq_refinedParabolic F B S).symm ▸ refinedUnipotent_le_parabolic F B S hg
    let p : relParabolic F B (B.flatten S) := ⟨g, hp⟩
    exact ⟨relEmbedding F B (B.flatten S) p, (mem_relProjection_ker_iff F B S p).mpr hg, rfl⟩
  · rintro ⟨p, hp, he⟩
    have hg : g ∈ relParabolic F B (B.flatten S) :=
      (mem_relParabolic F B (B.flatten S) g).mpr (he ▸ p.property)
    let q : relParabolic F B (B.flatten S) := ⟨g, hg⟩
    have heq : relEmbedding F B (B.flatten S) q = p := Subtype.ext he.symm
    apply (mem_relProjection_ker_iff F B S q).mp
    change (B.flatten S).leviProjection F (relEmbedding F B (B.flatten S) q) = 1
    rw [heq]
    exact hp

/-- The product of inner radicals embedded in the flattened upper radical. -/
def refinedLinearRadicalHom :
    (∀ i : Fin B.length, (S i).unipotentSubgroup F) →* (B.flatten S).unipotentSubgroup F :=
  ((B.leviEmbedding F).comp
    (MonoidHom.pi fun i => ((S i).unipotentSubgroup F).subtype.comp (Pi.evalMonoidHom _ i))).codRestrict
    _ (fun x => (mem_refinedUnipotent_iff_flattened B S _).mp (fun i _ => (x i).property))

theorem refinedLinearRadicalHom_injective :
    Function.Injective (refinedLinearRadicalHom (F := F) B S) := by
  intro x y he
  have hg := B.leviEmbedding_injective F (congrArg Subtype.val he)
  funext i
  exact Subtype.ext (congrFun hg i)

/-- The embedded product of inner radicals comprises the elements of the
flattened radical which belong to the coarse Levi. -/
theorem mem_range_refinedLinearRadicalHom_iff (z : (B.flatten S).unipotentSubgroup F) :
    z ∈ (refinedLinearRadicalHom B S).range ↔ z.val ∈ B.leviSubgroup F := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun i => (x i).val, rfl⟩
  · rintro ⟨g, hg⟩
    have hu := (mem_refinedUnipotent_iff_flattened B S g).mpr (hg.symm ▸ z.property)
    exact ⟨fun i => ⟨g i, hu i (Set.mem_univ _)⟩, Subtype.ext hg⟩

variable {A : Type v} [CommGroup A] (e : ℕ) (he : (e : F) ≠ 0)
  (hexp : ∀ a : A, a ^ e = 1)

/-- The section of the linear radical in a block-shape cover. -/
abbrev blockRadicalSection {s : ℕ} (C : BlockShape s)
    (τ : CentralTwoCocycle (GeneralLinear s F) A) :=
  (blockUnipotentSplitting C e he (projection τ) (projection_surjective τ)
    τ.ker_projection_le_center (τ.ker_projection_pow e hexp)).default

variable (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F))
  (hB : 0 < B.length)

/-- The canonical inner radical lift takes values in the determinant-power
subgroup of its coarse block. -/
def refinedPowerFactorRadicalHom (i : Fin B.length) :
    (S i).unipotentSubgroup F →* powerFactorPreimage B e κ H c i :=
  (blockRadicalSection e he hexp (S i) (twistedBlockCocycle B κ H c i)).val.codRestrict _ (fun x => by
    change projection (twistedBlockCocycle B κ H c i)
      ((blockRadicalSection e he hexp (S i) (twistedBlockCocycle B κ H c i)).val x) ∈
        determinantPowerSubgroup e (B.size i) F
    rw [(blockRadicalSection e he hexp (S i) (twistedBlockCocycle B κ H c i)).property,
      mem_determinantPowerSubgroup]
    exact ⟨1, (one_pow e).trans ((S i).determinant_eq_one_of_mem_unipotentSubgroup x.property).symm⟩)

set_option maxHeartbeats 600000 in
/-- On the product of the inner radicals, the determinant-power presentation
agrees with the canonical lift of the flattened radical. -/
theorem localAmbientPowerPresentation_refinedRadical
    (x : ∀ i : Fin B.length, (S i).unipotentSubgroup F) :
    ((localAmbientPowerPresentation B e κ H c σ m hexp hB).projection
      (fun i => refinedPowerFactorRadicalHom B S e he hexp κ H c i (x i))).val =
    (blockRadicalSection e he hexp (B.flatten S) σ).val (refinedLinearRadicalHom B S x) := by
  let s := (blockRadicalSection e he hexp (B.flatten S) σ).val
  let f := refinedLinearRadicalHom (F := F) B S
  let q := (localAmbientPowerPresentation B e κ H c σ m hexp hB).projection
  let i := MonoidHom.pi fun j =>
    (refinedPowerFactorRadicalHom B S e he hexp κ H c j).comp (Pi.evalMonoidHom _ j)
  let t := (powerLeviPreimage B e σ).subtype.comp (q.comp i)
  change t x = (s.comp f) x
  have hp (y : ∀ j : Fin B.length, (S j).unipotentSubgroup F) :
      projection σ (t y) = projection σ ((s.comp f) y) := by
    change projection σ ((q (i y)).val) = projection σ (s (f y))
    rw [(blockRadicalSection e he hexp (B.flatten S) σ).property,
      localAmbientPowerPresentation_val]
    change B.leviEmbedding F (fun j => (i y j).val.right) = (f y).val
    apply congrArg (B.leviEmbedding F)
    funext j
    exact (blockRadicalSection e he hexp (S j) (twistedBlockCocycle B κ H c j)).property (y j)
  let y (j : Fin B.length) := ((S j).unipotentSubgroupPowerEquiv e he).symm (x j)
  have hy : y ^ e = x := funext fun j => ((S j).unipotentSubgroupPowerEquiv e he).apply_symm_apply (x j)
  rw [← hy, map_pow, map_pow]
  exact pow_eq_of_map_eq_of_central_kernel e (projection σ)
    σ.ker_projection_le_center (σ.ker_projection_pow e hexp) (hp y)

/-- The split relative radical of the flattened shape inside the coarse Levi. -/
def refinedCoveredRadical : Subgroup (leviPreimage B σ) :=
  (blockRadicalSection e he hexp (B.flatten S) σ).val.range.subgroupOf (leviPreimage B σ)

/-- The central product map into the coarse covered Levi. -/
def coarsePowerProjection : (∀ i, powerFactorPreimage B e κ H c i) →* leviPreimage B σ :=
  (Subgroup.inclusion (powerLeviPreimage_le_leviPreimage B e σ)).comp
    (localAmbientPowerPresentation B e κ H c σ m hexp hB).projection

/-- The projection of a power tuple to the coarse linear block coordinates
is coordinatewise projection. -/
theorem coveredLeviBlockProjection_coarsePowerProjection
    (y : ∀ i, powerFactorPreimage B e κ H c i) :
    coveredLeviBlockProjection B σ (coarsePowerProjection B e hexp κ H c σ m hB y) =
      fun i => projection (twistedBlockCocycle B κ H c i) (y i).val := by
  apply B.leviEmbedding_injective F
  rw [leviEmbedding_coveredLeviBlockProjection]
  change projection σ ((localAmbientPowerPresentation B e κ H c σ m hexp hB).projection y).val = _
  rw [localAmbientPowerPresentation_val]
  rfl

/-- The product of lifted inner radicals maps onto the actual relative
radical in the coarse Levi. -/
theorem map_coarsePowerProjection_refinedRadical :
    (Subgroup.pi Set.univ
      (fun i => (refinedPowerFactorRadicalHom B S e he hexp κ H c i).range)).map
        (coarsePowerProjection B e hexp κ H c σ m hB) =
      refinedCoveredRadical B S e he hexp σ := by
  let R (i : Fin B.length) := refinedPowerFactorRadicalHom B S e he hexp κ H c i
  let p := coarsePowerProjection B e hexp κ H c σ m hB
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h (i : Fin B.length) : y i ∈ (R i).range := hy i (Set.mem_univ _)
    choose x hx using h
    change (p y).val ∈ (blockRadicalSection e he hexp (B.flatten S) σ).val.range
    have hy' : (fun i => R i (x i)) = y := funext hx
    refine ⟨refinedLinearRadicalHom B S x, ?_⟩
    rw [← hy']
    exact (localAmbientPowerPresentation_refinedRadical B S e he hexp κ H c σ m hB x).symm
  · rintro ⟨u, hu⟩
    have hproj : u.val = projection σ z.val :=
      ((blockRadicalSection e he hexp (B.flatten S) σ).property u).symm.trans
        (congrArg (projection σ) hu)
    have hr : u ∈ (refinedLinearRadicalHom B S).range :=
      (mem_range_refinedLinearRadicalHom_iff B S u).mpr (hproj.symm ▸ z.property)
    obtain ⟨x, hx⟩ := hr
    refine ⟨fun i => R i (x i), fun i _ => ⟨x i, rfl⟩, ?_⟩
    apply Subtype.ext
    exact (localAmbientPowerPresentation_refinedRadical B S e he hexp κ H c σ m hB x).trans
      (congrArg (blockRadicalSection e he hexp (B.flatten S) σ).val hx |>.trans hu)

/-- The central product map is injective on the product of inner radicals. -/
theorem injective_coarsePowerProjection_refinedRadical :
    Function.Injective
      ((coarsePowerProjection B e hexp κ H c σ m hB).comp
        (Subgroup.pi Set.univ
          (fun i => (refinedPowerFactorRadicalHom B S e he hexp κ H c i).range)).subtype) := by
  let R (i : Fin B.length) := refinedPowerFactorRadicalHom B S e he hexp κ H c i
  intro y z hyz
  have hrY (i : Fin B.length) : y.val i ∈ (R i).range := y.property i (Set.mem_univ _)
  have hrZ (i : Fin B.length) : z.val i ∈ (R i).range := z.property i (Set.mem_univ _)
  choose x hx using hrY
  choose w hw using hrZ
  have hp := congrArg (fun u : leviPreimage B σ => u.val) hyz
  change (coarsePowerProjection B e hexp κ H c σ m hB y.val).val =
    (coarsePowerProjection B e hexp κ H c σ m hB z.val).val at hp
  rw [← funext hx, ← funext hw] at hp
  change ((localAmbientPowerPresentation B e κ H c σ m hexp hB).projection
      (fun i => R i (x i))).val =
    ((localAmbientPowerPresentation B e κ H c σ m hexp hB).projection
      (fun i => R i (w i))).val at hp
  rw [localAmbientPowerPresentation_refinedRadical, localAmbientPowerPresentation_refinedRadical] at hp
  have hlin : refinedLinearRadicalHom B S x = refinedLinearRadicalHom B S w := by
    apply Subtype.ext
    simpa only [(blockRadicalSection e he hexp (B.flatten S) σ).property] using
      congrArg (projection σ) hp
  have heq := refinedLinearRadicalHom_injective B S hlin
  exact Subtype.ext ((funext hx).symm.trans
    ((congrArg (fun v i => R i (v i)) heq).trans (funext hw)))

section Topology

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (D : LocalSplitData (projection σ))
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))

include he in
/-- The power presentation into the covered Levi is continuous in the
induced topologies. -/
theorem continuous_coarsePowerProjection :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
      fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
    Continuous (coarsePowerProjection B e hexp κ H c σ m hB) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  exact (continuous_subtype_val.subtype_mk _).comp
    (localAmbientPowerPresentation_isOpenQuotientMap B e κ H c σ m hexp he D Dᵢ hB).continuous

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem coveredLeviBlockProjection_mem_refinedUnipotent
    (z : refinedCoveredRadical B S e he hexp σ) :
    coveredLeviBlockProjection B σ z.val ∈ refinedUnipotent F B S := by
  obtain ⟨u, hu⟩ := z.property
  have hu' : (blockRadicalSection e he hexp (B.flatten S) σ).val u = z.val.val := hu
  apply (mem_refinedUnipotent_iff_flattened B S _).mpr
  rw [leviEmbedding_coveredLeviBlockProjection, ← hu',
    (blockRadicalSection e he hexp (B.flatten S) σ).property]
  exact u.property

set_option maxHeartbeats 600000 in
/-- Projection to the linear blocks is a topological group isomorphism
from the covered relative radical to the product of the inner radicals. -/
def refinedCoveredRadicalCoordinates :
    letI : TopologicalSpace σ.Extension := D.topology
    refinedCoveredRadical B S e he hexp σ ≃ₜ*
      (∀ i : Fin B.length, (S i).unipotentSubgroup F) := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : ∀ i, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  let U := refinedCoveredRadical B S e he hexp σ
  let R (i : Fin B.length) := refinedPowerFactorRadicalHom B S e he hexp κ H c i
  let p := coarsePowerProjection B e hexp κ H c σ m hB
  let f : U → ∀ i : Fin B.length, (S i).unipotentSubgroup F := fun z i =>
    ⟨coveredLeviBlockProjection B σ z.val i,
      (Geometric.mem_refinedUnipotent F B S _).mp
        (coveredLeviBlockProjection_mem_refinedUnipotent B S e he hexp σ z) i⟩
  let g : (∀ i : Fin B.length, (S i).unipotentSubgroup F) → U := fun x =>
    ⟨p (fun i => R i (x i)), by
      change _ ∈ refinedCoveredRadical B S e he hexp σ
      rw [← map_coarsePowerProjection_refinedRadical B S e he hexp κ H c σ m hB]
      exact ⟨_, fun i _ => ⟨x i, rfl⟩, rfl⟩⟩
  have hg (x : ∀ i : Fin B.length, (S i).unipotentSubgroup F) : f (g x) = x := by
    funext j
    apply Subtype.ext
    change coveredLeviBlockProjection B σ (p (fun i => R i (x i))) j = (x j).val
    rw [coveredLeviBlockProjection_coarsePowerProjection]
    exact (blockRadicalSection e he hexp (S j) (twistedBlockCocycle B κ H c j)).property (x j)
  have hf : Function.Injective f := by
    intro x y heq
    obtain ⟨a, ha⟩ := x.property
    obtain ⟨b, hb⟩ := y.property
    replace ha : (blockRadicalSection e he hexp (B.flatten S) σ).val a = x.val.val := ha
    replace hb : (blockRadicalSection e he hexp (B.flatten S) σ).val b = y.val.val := hb
    have hab : a = b := by
      apply Subtype.ext
      have h := congrArg (fun w : ∀ i, (S i).unipotentSubgroup F =>
        B.leviEmbedding F (fun i => (w i).val)) heq
      change B.leviEmbedding F (coveredLeviBlockProjection B σ x.val) =
        B.leviEmbedding F (coveredLeviBlockProjection B σ y.val) at h
      rw [leviEmbedding_coveredLeviBlockProjection, leviEmbedding_coveredLeviBlockProjection,
        ← ha, ← hb, (blockRadicalSection e he hexp (B.flatten S) σ).property,
        (blockRadicalSection e he hexp (B.flatten S) σ).property] at h
      exact h
    exact Subtype.ext (Subtype.ext (ha.symm.trans (hab ▸ hb)))
  have hproj : Continuous (coveredLeviBlockProjection B σ) :=
    (B.leviEquivContinuous F).symm.continuous.comp
      ((D.continuous_projection.comp continuous_subtype_val).subtype_mk _)
  exact {
    toFun := f
    invFun := g
    left_inv := fun z => hf (hg (f z))
    right_inv := hg
    map_mul' := fun x y => by
      funext i
      apply Subtype.ext
      exact congrFun (map_mul (coveredLeviBlockProjection B σ) x.val y.val) i
    continuous_toFun := continuous_pi fun i =>
      ((continuous_apply i).comp (hproj.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply (continuous_coarsePowerProjection B e he hexp κ H c σ m hB D Dᵢ).comp
      apply continuous_pi
      intro i
      have : T2Space F := LocalFieldTopology.t2Space F
      let : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      have hR : Continuous (R i) :=
        (continuous_blockUnipotentSplitting e he (Dᵢ i)
          (projection_surjective (twistedBlockCocycle B κ H c i))
          (twistedBlockCocycle B κ H c i).ker_projection_le_center
          ((twistedBlockCocycle B κ H c i).ker_projection_pow e hexp) (S i)).subtype_mk _
      exact hR.comp (continuous_apply i) }

end Topology

end Langlands.KazhdanPatterson
