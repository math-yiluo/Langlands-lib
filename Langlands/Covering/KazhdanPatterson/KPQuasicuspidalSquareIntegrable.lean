import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalMaximalJacquet
import Langlands.Covering.KazhdanPatterson.KPSegmentCasselmanReduction
import Langlands.Covering.KazhdanPatterson.KPCasselmanSufficiency
import Langlands.Covering.KazhdanPatterson.KPStandardLeviCuspidality
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.CuspidalSupport.JacquetVanishingSubgroups

/-! # Essential square-integrability of genuine quasicuspidal representations -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open MeasureTheory (Measure)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- A two-block standard parabolic is proper. -/
theorem parabolic_ofPair_ne_top (F : Type u) [Field F] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b = r) : (BlockShape.ofPair a b ha hb h).parabolic F ≠ ⊤ := by
  intro htop
  have := CuspidalSupport.block_indices_subsingleton_of_parabolic_eq_top _ htop
  have h01 : (⟨0, by simp⟩ : Fin (BlockShape.ofPair a b ha hb h).length) =
      ⟨1, by simp⟩ := Subsingleton.elim _ _
  exact absurd (congrArg Fin.val h01) (by simp)

/-- An irreducible admissible quasicuspidal representation can be twisted to have unitary
central character. Its maximal Jacquet modules still vanish, so Casselman sufficiency applies. -/
theorem essentiallySquareIntegrableModuloCenter_of_isKPQuasicuspidal (hr : 0 < r)
    (L : KPGenuineSmoothRep.{v, u} σ D.topology ε) :
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    L.obj.IsIrreducible → IsAdmissible L.obj.representation →
    IsKPQuasicuspidal σ D hn L.obj.representation →
    ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ],
      L.obj.IsEssentiallySquareIntegrableModuloCenter μ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let Q := σ.Extension ⧸ Subgroup.center σ.Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  intro _ hi ha hq μ _
  let : Representation.IsIrreducible L.obj.representation := hi
  let : Nontrivial L.obj :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ σ.Extension) L.obj.representation.asModule
  obtain ⟨ω, ⟨_, hω⟩, _⟩ := admissibleSchur_centralCharacter L.obj.representation ha hi
  obtain ⟨s, hs⟩ := exists_kpRealPowerCharacter_unitaryCentralCharacter σ D hr hn
    L.obj.representation ω (SmoothRep.HasCentralCharacter.isOpen_ker L.obj hω) hω
  let πs := (kpRealPowerTwist (inl σ) (projection σ) D.continuous_projection
    (projection_inl σ) ε s).obj L
  have hqs : IsKPQuasicuspidal σ D hn πs.obj.representation :=
    IsKPQuasicuspidal.realPowerTwist σ D hn L.obj.representation hq s
  refine ⟨kpRealPowerCharacter (projection σ) s,
    isOpen_ker_kpRealPowerCharacter _ D.continuous_projection s,
    kpCasselmanSufficiency F r n hr hn σ D ε πs μ hs ?_⟩
  intro i
  have hB : (kpMaximalJacquetShape r i).parabolic F ≠ ⊤ := parabolic_ofPair_ne_top F _ _ _
  have := subsingleton_kpNormalizedJacquet_of_isKPQuasicuspidal σ D hn ε πs hqs _ hB
  exact hasStrictLocalSpectrum_of_subsingleton

end Langlands.KazhdanPatterson
