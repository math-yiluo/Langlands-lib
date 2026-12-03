import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Representation.Classification.SegmentHeadJacquetStatement
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic

/-! # A strict Jacquet spectral test for square-integrability on a finite cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open MeasureTheory (Measure)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)

attribute [local instance] trivialCoefficientAction

universe u v

section Prefix

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (B : BlockShape r)

/-- In the first `j` blocks take the scalar uniformizer, and in the remaining
blocks take the identity. -/
def kpPrefixUniformizerBlocks (j : ℕ) : B.Levi F :=
  fun i => GeneralLinear.scalar
    (if i.val < j then (LocalFieldData.ofInstances F).uniformizerUnit else 1)

/-- Lift the prefix scalar matrix to the covered Levi and raise it to the
degree of the roots of unity. -/
def kpLeviPrefixUniformizerPower (j : ℕ) : leviPreimage B σ :=
  let m := kpPrefixUniformizerBlocks (F := F) B j
  (⟨sectionMap σ (B.leviEmbedding F m), m, rfl⟩ : leviPreimage B σ) ^ n

theorem coveredLeviBlockProjection_kpLeviPrefixUniformizerPower (j : ℕ) :
    coveredLeviBlockProjection B σ (kpLeviPrefixUniformizerPower σ B j) =
      kpPrefixUniformizerBlocks (F := F) B j ^ n := by
  rw [kpLeviPrefixUniformizerPower, map_pow]
  congr 1
  apply B.leviEmbedding_injective F
  rw [leviEmbedding_coveredLeviBlockProjection, projection_sectionMap]

theorem kpLeviPrefixUniformizerPower_mem_center (j : ℕ) :
    kpLeviPrefixUniformizerPower σ B j ∈ Subgroup.center (leviPreimage B σ) := by
  let m := kpPrefixUniformizerBlocks (F := F) B j
  let x : leviPreimage B σ := ⟨sectionMap σ (B.leviEmbedding F m), m, rfl⟩
  apply pow_mem_center_of_coveredLeviBlockProjection_mem_center σ B x
  have hx : coveredLeviBlockProjection B σ x = m := by
    apply B.leviEmbedding_injective F
    rw [leviEmbedding_coveredLeviBlockProjection]
    rfl
  rw [hx, Subgroup.mem_center_iff]
  intro y
  funext i
  exact (Matrix.GeneralLinearGroup.scalar_commute _ (y i)).symm

end Prefix

/-- The two positive blocks meeting at the simple root `i`. -/
def kpMaximalJacquetShape (r : ℕ) (i : Fin (r - 1)) : BlockShape r :=
  BlockShape.ofPair (i.val + 1) (r - (i.val + 1)) (by omega) (by omega) (by omega)

/-- The strict, locally finite spectrum condition for one endomorphism. -/
def HasStrictLocalSpectrum {V : Type v} [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V) :
    Prop :=
  ∀ x : V, ∃ p : Polynomial ℂ, p.Monic ∧
    (∀ a : ℂ, p.IsRoot a → ‖a‖ < 1) ∧ Polynomial.aeval A p x = 0

section Criterion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- Test the action of the first-block scalar uniformizer power on the
normalized Jacquet module of every proper maximal standard parabolic. -/
def HasStrictKPMaximalJacquetSpectra (π : KPGenuineSmoothRep.{v, u} σ D.topology ε) : Prop :=
  letI : TopologicalSpace σ.Extension := D.topology
  ∀ i : Fin (r - 1),
    let B := kpMaximalJacquetShape r i
    let J := ((kpNormalizedJacquet σ D hn ε B).obj π).obj
    HasStrictLocalSpectrum (J.representation (kpLeviPrefixUniformizerPower σ B 1))

end Criterion

/-- Casselman sufficiency in the maximal-ray formulation for a genuine smooth
representation, with explicit locally finite strict Jacquet spectrum. -/
def KPCasselmanSufficiencyStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (_hr : 0 < r) (hn : (n : F) ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (π : KPGenuineSmoothRep.{v, u} σ D.topology ε),
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ],
      Nonempty (UnitaryCentralCharacter π.obj.representation) →
      HasStrictKPMaximalJacquetSpectra σ D hn ε π →
      π.obj.IsSquareIntegrableModuloCenter μ

end Langlands.KazhdanPatterson
