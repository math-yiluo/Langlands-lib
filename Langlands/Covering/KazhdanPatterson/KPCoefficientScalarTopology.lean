import Langlands.Covering.KazhdanPatterson.KPTraceLocalCentre
import Langlands.Covering.KazhdanPatterson.KPLiftCentralCharacters
import Langlands.Covering.KazhdanPatterson.ContinuousUnipotentSplittings
import Langlands.Covering.KazhdanPatterson.LocalCoverMaps
import Langlands.Global.SplitCoverLeftCosetProjection

/-! # The topology of the scalar powers and coefficients in the centre -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar scalarEmbedding)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

/-- The coefficient and scalar-power homomorphism is continuous and open, and proper
as a map onto its range. -/
def KPCoefficientScalarTopologyStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : Type} [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {r n : ℕ} [NeZero n], 0 < r → (n : F) ≠ 0 →
  ∀ (σ : CentralTwoCocycle (GeneralLinear r F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hA : ∀ a : A, a ^ n = 1)
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (D : LocalSplitData (projection σ)),
    letI := D.topology
    let β := coefficientScalarPower σ H c hA hσ
    Continuous β ∧ IsOpenMap β ∧ IsProperMap β.rangeRestrict

theorem kpCoefficientScalarTopology : KPCoefficientScalarTopologyStatement := by
  intro F _ _ _ _ A _ _ _ _ r n _ hr hn σ H c hA hσ D β
  let := D.topology
  let := D.isTopologicalGroup
  let p := kpCenterScalarProjection σ hr
  have hproj (a : A × Fˣ) : projection σ (β a).val = scalar (a.2 ^ n) := by
    change projection σ (inl σ a.1 * scalarPowerLift σ n a.2) = _
    rw [map_mul, NormalizedTwoCocycle.Extension.projection_inl, one_mul, projection_scalarPowerLift]
  have he (a : A × Fˣ) : p (β a) = a.2 ^ n := by
    apply (scalarEmbedding (R := F) hr).injective
    exact (scalar_kpCenterScalarProjection σ hr (β a)).trans (hproj a)
  have hpow := localFieldPowerMapOpenAtOne_units n hn
  let j : Fˣ →* A × Fˣ := MonoidHom.inr A Fˣ
  have hcont : Continuous (β.comp j) := by
    let u : Fˣ →* GeneralLinear r F := GeneralLinear.scalar.comp (powMonoidHom n)
    have hu : Continuous u := GeneralLinear.scalarContinuous.continuous.comp (continuous_id.pow n)
    exact (D.continuous_lift_of_powerMapOpenAtOne hpow σ.ker_projection_le_center
      (σ.ker_projection_pow n hA) u hu ((Subgroup.center σ.Extension).subtype.comp (β.comp j))
      (fun z => hproj (j z))).subtype_mk (fun z => (β (j z)).property)
  have hc : Continuous β := by
    have hl : Continuous (fun a : A => β (a, 1)) := continuous_of_discreteTopology
    have heq : (fun a : A × Fˣ => β (a.1, 1) * (β.comp j) a.2) = β := by
      funext a
      change β (a.1, 1) * β (1, a.2) = β a
      rw [← map_mul]
      simp
    rw [← heq]
    exact (hl.comp continuous_fst).mul (hcont.comp continuous_snd)
  have hp : Continuous p := continuous_kpCenterScalarProjection σ D hr
  have hi : IsLocallyInjective p := by
    intro x
    obtain ⟨U, hU, hx, hu⟩ := D.isLocalHomeomorph_projection.isLocallyInjective x.val
    refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hx, ?_⟩
    intro y hy z hz hyz
    apply Subtype.ext
    apply hu hy hz
    rw [← scalar_kpCenterScalarProjection σ hr y, ← scalar_kpCenterScalarProjection σ hr z]
    exact congrArg scalar hyz
  have ho : IsOpenMap β := by
    apply isOpenMap_of_locallyInjective_comp hc hp hi
    have hmap : IsOpenMap (powMonoidHom (α := Fˣ) n) :=
      isOpenMap_of_comp_eq_pow _ (MonoidHom.id Fˣ) continuous_id (fun _ => rfl) hpow
    rw [show (p ∘ β) = (powMonoidHom n) ∘ (Prod.snd : A × Fˣ → Fˣ) from funext he]
    exact hmap.comp isOpenMap_snd
  refine ⟨hc, ho, Global.isProperMap_groupHom_of_finiteKernel
    (hc.subtype_mk (fun a => show β a ∈ β.range from ⟨a, rfl⟩)) (ho.codRestrict _)
    β.rangeRestrict_surjective ?_⟩
  apply Set.Finite.subset ((Set.finite_univ (α := A)).prod
    (Set.finite_range (fun z : rootsOfUnity n F => z.val)))
  intro a ha
  have hb : β a = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
  have ha' := he a
  rw [hb, map_one] at ha'
  exact ⟨Set.mem_univ _, ⟨⟨a.2, ha'.symm⟩, rfl⟩⟩

end Langlands.KazhdanPatterson
