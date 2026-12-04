import Langlands.Covering.KazhdanPatterson.KPCentralUnitarization
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact
import Langlands.Group.LeftQuotientInversion
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.MatrixCoefficient.NormRegularityProof
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability
import Langlands.Representation.RankinSelberg.RankOneCharacterReductionProof
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Essential square-integrability on a rank-one cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant scalar)
open MeasureTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear 1 F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

local notation "T" => LocalFieldData.ofInstances F

/-- In rank one, the preimages of scalar annuli of order `0, …, n - 1`. -/
def kpRankOneCentralQuotientRepresentatives : Set σ.Extension :=
  projection σ ⁻¹' (⋃ i : Fin n,
    (fun a : Fˣ => scalar ((T).uniformizerUnit ^ i.val * a)) ''
      {a : Fˣ | (T).normalizedAbs (a : F) = 1})

private theorem isCompact_kpRankOneCentralQuotientRepresentatives (hn : (n : F) ≠ 0) :
    letI := D.topology
    IsCompact (kpRankOneCentralQuotientRepresentatives σ) := by
  let : TopologicalSpace σ.Extension := D.topology
  apply (isProperMap_projection σ D hn).isCompact_preimage
  apply isCompact_iUnion
  intro i
  exact (T).isCompact_normalizedAbs_eq_one_units.image
    (GeneralLinear.scalarContinuous.continuous.comp (continuous_const.mul continuous_id))

/-- The actual central quotient of a rank-one cover is compact. -/
theorem kpRankOne_compactSpace_centralQuotient (hn : (n : F) ≠ 0) :
    letI := D.topology
    CompactSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  apply Induction.compactSpace_quotient_of_compact_representatives _
    (isCompact_kpRankOneCentralQuotientRepresentatives σ D hn)
  intro g
  obtain ⟨z, hz⟩ := exists_kpCentralDeterminantOrder_uniformizer σ
  rw [one_mul] at hz
  let δ := (T).ordUnits.comp (determinant.comp (projection σ))
  let d := (δ g).toAdd
  have hn' : 0 < (n : ℤ) := by
    have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
    exact_mod_cast Nat.pos_of_ne_zero hn0
  let i : Fin n := ⟨(d % n).toNat, by
    have := Int.emod_lt_of_pos d hn'
    omega⟩
  have hi : (i.val : ℤ) = d % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
  let p := z ^ (d / n)
  let x := g * p.val⁻¹
  refine ⟨x, ?_, p.val, p.property, by dsimp [x]; group⟩
  have hp : (δ p.val).toAdd = (d / n) * n := by
    change (kpCentralDeterminantOrder σ (z ^ (d / n))).toAdd = _
    rw [map_zpow, toAdd_zpow, hz, zsmul_eq_mul]
    rfl
  let b := determinant (projection σ x)
  have hb : (T).ord (b : F) = i.val := by
    change (δ (g * p.val⁻¹)).toAdd = i.val
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, hp, hi]
    have h := Int.emod_add_mul_ediv d (n : ℤ)
    change d + -((d / n) * n) = d % n
    rw [mul_comm (d / n)]
    omega
  change projection σ x ∈ ⋃ j : Fin n,
    (fun a : Fˣ => scalar ((T).uniformizerUnit ^ j.val * a)) ''
      {a : Fˣ | (T).normalizedAbs (a : F) = 1}
  apply Set.mem_iUnion.mpr
  refine ⟨i, ((T).uniformizerUnit ^ i.val)⁻¹ * b, ?_, ?_⟩
  · apply ((T).ord_eq_zero_iff_normalizedAbs _).mp
    have h : ((T).ordUnits (((T).uniformizerUnit ^ i.val)⁻¹ * b)).toAdd = 0 := by
      rw [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, nsmul_eq_mul,
        LocalFieldData.ordUnits_apply, LocalFieldData.ordUnits_apply,
        LocalFieldData.uniformizerUnit_val, LocalFieldData.ord_uniformizer, hb]
      simp
    exact h
  · change scalar ((T).uniformizerUnit ^ i.val * (((T).uniformizerUnit ^ i.val)⁻¹ * b)) =
      projection σ x
    rw [mul_inv_cancel_left]
    exact RankinSelberg.scalar_determinant_rankOne (projection σ x)

/-- Every irreducible smooth complex representation of a rank-one cover is essentially
square-integrable on the actual central quotient for every Borel Haar measure. -/
theorem kpRankOne_essentiallySquareIntegrableModuloCenter (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ]
      (π : SmoothRep.{0, u, v} ℂ σ.Extension), π.IsIrreducible →
      π.IsEssentiallySquareIntegrableModuloCenter μ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let Q := σ.Extension ⧸ Subgroup.center σ.Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let : Finite (rootsOfUnity n F) := by
    have : NeZero n := ⟨by rintro rfl; exact hn (by simp)⟩
    infer_instance
  let : CompactSpace Q := kpRankOne_compactSpace_centralQuotient σ D hn
  change ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ]
    (π : SmoothRep.{0, u, v} ℂ σ.Extension), π.IsIrreducible →
    π.IsEssentiallySquareIntegrableModuloCenter μ
  intro μ _ π hπ
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover σ D π hπ
  have hrep : Representation.IsIrreducible π.representation := hπ
  let : Representation.IsIrreducible π.representation := hrep
  let : Nontrivial π :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ σ.Extension) π.representation.asModule
  have hopen := SmoothRep.HasCentralCharacter.isOpen_ker π (ω := χ) hχ
  obtain ⟨s, ⟨c⟩⟩ :=
    exists_kpRealPowerCharacter_unitaryCentralCharacter σ D Nat.one_pos hn
      π.representation χ hopen hχ
  let ν := kpRealPowerCharacter (projection σ) s
  have hν := isOpen_ker_kpRealPowerCharacter (projection σ) D.continuous_projection s
  refine ⟨ν, hν, c, fun ℓ x => ?_⟩
  exact (c.continuous_coefficientNorm ℓ x ((π.twist ν hν).isSmooth x)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Langlands.KazhdanPatterson
