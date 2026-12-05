import Langlands.Covering.KazhdanPatterson.RefinedCoverFirstAdjunction
import Langlands.Covering.KazhdanPatterson.RefinedCoverModulus
import Langlands.Covering.KazhdanPatterson.AmbientPowerLeviTopology
import Langlands.Covering.KazhdanPatterson.KPRefinedPowerLevi
import Langlands.Representation.Induction.OpenSubgroupRestriction
import Langlands.Representation.Induction.SmoothQuotientInflation
import Langlands.Representation.Clifford.Classes

/-! # Relative covered induction restricted to determinant powers and pulled back to the blocks -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)

universe u v

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id _) (B.leviEmbedding F))
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)

set_option quotPrecheck false

local notation "M" => leviPreimage B σ
local notation "T" => kpParabolicTriple σ D hn (B.flatten S)
local notation "P'" => (T).P.subgroupOf (leviPreimage B σ)
local notation "N₀" => coveredLeviPowerOpenSubgroup B n σ hn D
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "N̂" => ∀ i, powerFactorPreimage B n κ H c i

/-- Every element of the covered coarse Levi is a product of an element of the covered relative
parabolic and an element of the blockwise determinant-power subgroup. -/
theorem refinedParabolic_factor_power :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ x : M, ∃ p : P', ∃ y : N₀, x = (p : M) * (y : M) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro x
  obtain ⟨y, z, h⟩ := leviPreimage_factor_refined_power B S n σ x
  have hyP : (y : σ.Extension) ∈ (T).P := (T).M_le_P y.property
  let w := coveredLeviPowerEquiv B n σ z
  exact ⟨⟨⟨y.val, leviPreimage_flatten_le B S σ y.property⟩, hyP⟩, ⟨w.val, w.property⟩,
    Subtype.ext h⟩

/-- Restricting the relative covered induction to the blockwise determinant-power subgroup gives
smooth induction from the intersection with the relative parabolic, with the normalized
inducing action restricted to that intersection. -/
def refinedInductionPowerEquiv
    (A : letI : TopologicalSpace σ.Extension := D.topology;
      SmoothRep.{0, u, v} ℂ (leviPreimage (B.flatten S) σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
    let α := inducingRepresentation (refinedCoveredDecomposition B S σ D hn)
      ((T).closed_U.preimage continuous_subtype_val)
      (SmoothRep.pullback (subgroupOfContinuousEquiv (leviPreimage_flatten_le B S σ)) A)
    Representation.Equiv
      (((refinedCoveredInductionFunctor.{u, v} B S σ D hn).obj A).representation.comp
        (N₀).toSubgroup.subtype)
      (Induction.smoothInduced ((P').comap (N₀).toSubgroup.subtype)
        (Induction.openSubgroupInducingRepresentation P' N₀ α)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
  dsimp only
  exact Induction.openSubgroupInductionEquiv P' N₀ _ (refinedParabolic_factor_power B S σ D hn)

/-- The power presentation of the blockwise determinant-power subgroup, as a homomorphism onto
that subgroup. -/
def coarsePowerQuotient :
    letI : TopologicalSpace σ.Extension := D.topology
    (N̂) →* (N₀).toSubgroup :=
  letI : TopologicalSpace σ.Extension := D.topology
  (coarsePowerProjection B n hA κ H c σ m hB).codRestrict (N₀).toSubgroup fun y =>
    (mem_coveredLeviPowerSubgroup_iff B n σ _).mpr
      ((localAmbientPowerPresentation B n κ H c σ m hA hB).projection y).property

theorem coe_coarsePowerQuotient (y : N̂) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((coarsePowerQuotient B σ D hn κ H c m hB y : leviPreimage B σ)) =
      coarsePowerProjection B n hA κ H c σ m hB y := rfl

theorem coarsePowerQuotient_surjective :
    letI : TopologicalSpace σ.Extension := D.topology
    Function.Surjective (coarsePowerQuotient B σ D hn κ H c m hB) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro x
  obtain ⟨y, hy⟩ := (localAmbientPowerPresentation B n κ H c σ m hA hB).surjective
    ((coveredLeviPowerEquiv B n σ).symm ⟨x.val, x.property⟩)
  have h := congrArg Subtype.val hy
  exact ⟨y, Subtype.ext (Subtype.ext h)⟩

/-- The power presentation onto the determinant-power subgroup is continuous and open. -/
theorem coarsePowerQuotient_continuous_isOpenMap :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace (powerFactorPreimage B n κ H c i) :=
      fun i => powerFactorPreimageTopology B n κ H c i (Dᵢ i)
    Continuous (coarsePowerQuotient B σ D hn κ H c m hB) ∧
      IsOpenMap (coarsePowerQuotient B σ D hn κ H c m hB) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (powerFactorPreimage B n κ H c i) :=
    fun i => powerFactorPreimageTopology B n κ H c i (Dᵢ i)
  have hq := localAmbientPowerPresentation_isOpenQuotientMap B n κ H c σ m hA hn D Dᵢ hB
  let e := coveredLeviPowerEquivContinuous B n σ D
  have hc : Continuous (fun y : N̂ => e ((localAmbientPowerPresentation B n κ H c σ m hA hB).projection y)) :=
    e.continuous.comp hq.continuous
  have ho : IsOpenMap (fun y : N̂ => e ((localAmbientPowerPresentation B n κ H c σ m hA hB).projection y)) :=
    e.toHomeomorph.isOpenMap.comp hq.isOpenMap
  exact ⟨hc, ho⟩

/-- Restricting the relative covered induction to the determinant-power subgroup and pulling it
back to the product of the blockwise determinant-power preimages gives smooth induction from
the preimage of the relative parabolic. -/
def refinedInductionPowerPullbackEquiv
    (A : letI : TopologicalSpace σ.Extension := D.topology;
      SmoothRep.{0, u, v} ℂ (leviPreimage (B.flatten S) σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
    letI : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension :=
      fun i => (Dᵢ i).topology
    letI : ∀ i, IsTopologicalGroup (twistedBlockCocycle B κ H c i).Extension :=
      fun i => (Dᵢ i).isTopologicalGroup
    let α := inducingRepresentation (refinedCoveredDecomposition B S σ D hn)
      ((T).closed_U.preimage continuous_subtype_val)
      (SmoothRep.pullback (subgroupOfContinuousEquiv (leviPreimage_flatten_le B S σ)) A)
    let q := coarsePowerQuotient B σ D hn κ H c m hB
    Representation.Equiv
      ((((refinedCoveredInductionFunctor.{u, v} B S σ D hn).obj A).representation.comp
        (N₀).toSubgroup.subtype).comp q)
      (Induction.smoothInduced (((P').comap (N₀).toSubgroup.subtype).comap q)
        ((Induction.openSubgroupInducingRepresentation P' N₀ α).comp
          (q.subgroupComap ((P').comap (N₀).toSubgroup.subtype)))) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
  let : ∀ i, IsTopologicalGroup (twistedBlockCocycle B κ H c i).Extension :=
    fun i => (Dᵢ i).isTopologicalGroup
  let q := coarsePowerQuotient B σ D hn κ H c m hB
  have hq := coarsePowerQuotient_continuous_isOpenMap B σ D hn κ H c m Dᵢ hB
  exact (Clifford.equivComp (refinedInductionPowerEquiv B S σ D hn A) q).trans
    (Induction.smoothQuotientInductionEquiv q (coarsePowerQuotient_surjective B σ D hn κ H c m hB)
      _ _ hq.1 hq.2)

end Langlands.KazhdanPatterson
