import Langlands.Representation.Hecke.LevelHeckePowerContraction
import Langlands.Shimura.ProPLevels
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.Covering.KazhdanPatterson.LocalSplitTopology

/-! # Contraction by powers for local unit groups and split neighborhoods -/

noncomputable section

namespace Langlands.Shimura.LevelHecke

open ValuativeRel Topology Filter

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem exists_contraction_exponent :
    ∃ r : ℕ, 0 < r ∧ valuation F (r : F) < 1 := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have hc : IsCompact ((valuation F).integer : Set F) :=
    isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace 𝒪[F]))
  obtain ⟨x, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := fun n : ℕ => (n : F))
    (fun n => natCast_mem (valuation F).integer n)
  have he := ((hlim.comp (tendsto_add_atTop_nat 1)).sub hlim).norm
  rw [sub_self, norm_zero] at he
  obtain ⟨i, hi⟩ := (he.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨φ (i+1) - φ i, Nat.sub_pos_of_lt (hφ (Nat.lt_succ_self _)), ?_⟩
  rw [Nat.cast_sub (hφ.monotone (Nat.le_succ i)), ← (valuation F).map_one, ← not_le,
    ← LocalGalois.localNormedField_le, norm_one]
  exact not_le.mpr hi

/-- A positive integer in the maximal ideal of the valuation ring. -/
def contractionExponent : ℕ := (exists_contraction_exponent F).choose

theorem hasPowerContraction_units (A : Type*) [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsModuleTopology F A] : HasPowerContraction Aˣ := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let p := contractionExponent F
  have hp : ‖(p : F)‖ < 1 := by
    rw [← norm_one (α := F), ← not_le, LocalGalois.localNormedField_le, map_one]
    exact not_le.mpr (exists_contraction_exponent F).choose_spec.2
  have h0 : (0 : ℝ) < 1/2 := by norm_num
  have h1 : (1 : ℝ)/2 < 1 := by norm_num
  exact ⟨p, (exists_contraction_exponent F).choose_spec.1,
    regularPrincipalUnits F A (1/2) h0.le h1,
    isOpen_regularPrincipalUnits F A h0 h1, Subgroup.one_mem _,
    isTopologicallyPTorsion_regularPrincipalUnits F A hp (1/2) h0.le h1⟩

theorem hasPowerContraction_GL (r : ℕ) :
    HasPowerContraction (Matrix.GeneralLinearGroup (Fin r) F) := by
  let : IsModuleTopology F (Matrix (Fin r) (Fin r) F) :=
    inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  exact hasPowerContraction_units F (Matrix (Fin r) (Fin r) F)

theorem hasPowerContraction_localSplitGL {r : ℕ} {E : Type*} [Group E]
    {π : E →* Matrix.GeneralLinearGroup (Fin r) F} (D : KazhdanPatterson.LocalSplitData π) :
    let _ := D.topology
    HasPowerContraction E := by
  let : TopologicalSpace E := D.topology
  exact (hasPowerContraction_GL F r).of_open_map D.base.toSubgroup D.lift
    D.isOpenEmbedding_lift.continuous D.isOpenEmbedding_lift.isOpenMap

end Langlands.Shimura.LevelHecke
