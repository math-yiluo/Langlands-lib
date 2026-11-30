import Langlands.Covering.KazhdanPatterson.AmbientPowerLevi
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex

/-! # The open normal subgroup of the covered Levi defined by determinant powers -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open Set Topology

attribute [local instance] trivialCoefficientAction

universe uF uA

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- Project the actual covered Levi to its linear block coordinates. -/
def coveredLeviBlockProjection : leviPreimage B σ →* B.Levi F :=
  (B.leviEquiv F).symm.toMonoidHom.comp ((projection σ).subgroupComap (B.leviSubgroup F))

@[simp]
theorem leviEmbedding_coveredLeviBlockProjection (x : leviPreimage B σ) :
    B.leviEmbedding F (coveredLeviBlockProjection B σ x) = projection σ x.val :=
  congrArg Subtype.val ((B.leviEquiv F).apply_symm_apply ((projection σ).subgroupComap (B.leviSubgroup F) x))

/-- Record the class of the determinant of each block modulo powers, using its linear quotient. -/
def blockPowerQuotientMap : B.Levi F →*
    (∀ i : Fin B.length, GeneralLinear (B.size i) F ⧸ determinantPowerSubgroup e (B.size i) F) :=
  MonoidHom.pi (fun i => (QuotientGroup.mk' (determinantPowerSubgroup e (B.size i) F)).comp
    (Pi.evalMonoidHom _ i))

/-- Characterize the kernel by the determinant-power subgroup of each block. -/
theorem mem_blockPowerQuotientMap_ker_iff (g : B.Levi F) :
    g ∈ (blockPowerQuotientMap (F := F) B e).ker ↔
      ∀ i, g i ∈ determinantPowerSubgroup e (B.size i) F := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h i
    exact (QuotientGroup.eq_one_iff _).mp (congrFun h i)
  · intro h
    exact funext fun i => (QuotientGroup.eq_one_iff _).mpr (h i)

/-- The full preimage of the determinant-power block matrices, as a subgroup of the covered Levi. -/
def coveredLeviPowerSubgroup : Subgroup (leviPreimage B σ) :=
  (blockPowerQuotientMap (F := F) B e).ker.comap (coveredLeviBlockProjection B σ)

instance : (coveredLeviPowerSubgroup B e σ).Normal :=
  inferInstanceAs (((blockPowerQuotientMap (F := F) B e).ker.comap (coveredLeviBlockProjection B σ)).Normal)

/-- The two full preimages agree inside the ambient cover. -/
theorem mem_coveredLeviPowerSubgroup_iff (x : leviPreimage B σ) :
    x ∈ coveredLeviPowerSubgroup B e σ ↔ x.val ∈ powerLeviPreimage B e σ := by
  change (coveredLeviBlockProjection B σ x) ∈ (blockPowerQuotientMap (F := F) B e).ker ↔ _
  rw [mem_blockPowerQuotientMap_ker_iff]
  constructor
  · intro hx
    exact ⟨fun i => ⟨coveredLeviBlockProjection B σ x i, hx i⟩,
      leviEmbedding_coveredLeviBlockProjection B σ x⟩
  · rintro ⟨g, hg⟩ i
    have h := B.leviEmbedding_injective F (hg.trans (leviEmbedding_coveredLeviBlockProjection B σ x).symm)
    exact congrFun h i ▸ (g i).property

/-- Regard the determinant-power subgroup of the ambient cover as a subgroup of its Levi. -/
def coveredLeviPowerEquiv : powerLeviPreimage B e σ ≃* coveredLeviPowerSubgroup B e σ where
  toFun x := ⟨⟨x.val, powerLeviPreimage_le_leviPreimage B e σ x.property⟩,
    (mem_coveredLeviPowerSubgroup_iff B e σ _).mpr x.property⟩
  invFun x := ⟨x.val.val, (mem_coveredLeviPowerSubgroup_iff B e σ _).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

section Local

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (he : (e : F) ≠ 0)

include he in
/-- The determinant-power subgroup has finite index in the actual covered Levi. -/
theorem coveredLeviPowerSubgroup_finiteIndex : (coveredLeviPowerSubgroup B e σ).FiniteIndex := by
  let Q (i : Fin B.length) := GeneralLinear (B.size i) F ⧸ determinantPowerSubgroup e (B.size i) F
  let : ∀ i : Fin B.length, Finite (Q i) := fun i => by
    let : (determinantPowerSubgroup e (B.size i) F).FiniteIndex :=
      determinantPowerSubgroup_finiteIndex e he (B.size i)
    exact Subgroup.finite_quotient_of_finiteIndex
  let q := blockPowerQuotientMap (F := F) B e
  let : Finite q.range := inferInstanceAs (Finite {x : ∀ i, Q i // x ∈ q.range})
  exact inferInstanceAs ((q.ker.comap (coveredLeviBlockProjection B σ)).FiniteIndex)

/-- The covered determinant-power subgroup is open in the local covered Levi. -/
def coveredLeviPowerOpenSubgroup (D : LocalSplitData (projection σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    OpenSubgroup (leviPreimage B σ) := by
  letI : TopologicalSpace σ.Extension := D.topology
  have hc : Continuous (coveredLeviBlockProjection B σ) := (B.leviEquivContinuous F).symm.continuous.comp
    ((D.continuous_projection.comp continuous_subtype_val).subtype_mk _)
  have ho : IsOpen (Set.pi Set.univ fun i : Fin B.length =>
      (determinantPowerSubgroup e (B.size i) F : Set (GeneralLinear (B.size i) F))) :=
    isOpen_set_pi Set.finite_univ (fun i _ => (determinantPowerOpenSubgroup e he (B.size i)).isOpen)
  refine ⟨coveredLeviPowerSubgroup B e σ, ?_⟩
  convert ho.preimage hc using 1
  ext x
  change coveredLeviBlockProjection B σ x ∈ (blockPowerQuotientMap (F := F) B e).ker ↔
    coveredLeviBlockProjection B σ x ∈ Set.pi Set.univ _
  simpa only [Set.mem_pi, Set.mem_univ, true_implies, SetLike.mem_coe] using
    mem_blockPowerQuotientMap_ker_iff B e (coveredLeviBlockProjection B σ x)

/-- The nesting of the preimages preserves their induced local topologies. -/
def coveredLeviPowerEquivContinuous (D : LocalSplitData (projection σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    powerLeviPreimage B e σ ≃ₜ* coveredLeviPowerSubgroup B e σ := by
  letI : TopologicalSpace σ.Extension := D.topology
  exact { toMulEquiv := coveredLeviPowerEquiv B e σ
          continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
          continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

end Local
end Langlands.KazhdanPatterson
