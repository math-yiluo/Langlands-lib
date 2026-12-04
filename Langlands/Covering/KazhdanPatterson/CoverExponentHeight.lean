import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductRealTwist
import Langlands.Group.PositiveCharacterExtension
import Langlands.Representation.Induction.CovariantRescaling

/-! # The common function space for determinant twists on a covered parabolic -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Induction ClosedSemidirect
open scoped NNReal BigOperators

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

private def kpIntegralOpenSubgroup (hr : 0 < r) : OpenSubgroup (GeneralLinear r F) := by
  cases r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ r => exact Conductor.levelOpenSubgroup F r 0

private theorem coe_kpIntegralOpenSubgroup (hr : 0 < r) :
    (kpIntegralOpenSubgroup (F := F) hr : Set (GeneralLinear r F)) =
      GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) r := by
  cases r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ r =>
    rw [GeneralLinear.Iwasawa.integralRange_succ]
    change (Conductor.levelSubgroup F r 0 : Set (GeneralLinear (r + 1) F)) = _
    rw [Conductor.levelSubgroup_zero]

variable (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

local notation "T" => kpParabolicTriple σ D hn B

private def kpParabolicBlockProjection (i : Fin B.length) :
    letI := D.topology
    (T).P →* GeneralLinear (B.size i) F :=
  letI := D.topology
  (Pi.evalMonoidHom (fun j => GeneralLinear (B.size j) F) i).comp
    ((coveredLeviBlockProjection B σ).comp (T).projection)

/-- The positive character of the covered parabolic formed by the given real
powers of its block determinant norms. -/
def kpParabolicExponentModulus (a : Fin B.length → ℝ) :
    letI := D.topology
    (T).P →* ℝ≥0ˣ :=
  letI := D.topology
  ∏ i, (Units.map (NNReal.rpowMonoidHom (a i))).comp
    ((JacquetLanglands.determinantNorm F (B.size i)).comp (kpParabolicBlockProjection σ D hn B i))

/-- Powers of the parabolic exponent modulus equal the block character pulled
back through the actual covered Levi projection. -/
theorem realPowerCharacter_kpParabolicExponentModulus (a : Fin B.length → ℝ) (s : ℝ) :
    letI := D.topology
    realPowerCharacter (kpParabolicExponentModulus σ D hn B a) s =
      (coveredLeviBlockRealPowerCharacter B σ (fun i => s * a i)).comp (T).projection := by
  let := D.topology
  apply MonoidHom.ext
  intro q
  apply Units.ext
  refine Eq.trans ?_ (coe_coveredLeviBlockRealPowerCharacter B σ (fun i => s * a i)
    ((T).projection q)).symm
  rw [coe_realPowerCharacter]
  have h (i : Fin B.length) :
      ((JacquetLanglands.determinantNorm F (B.size i)
        (kpParabolicBlockProjection σ D hn B i q) : ℝ≥0) : ℝ) =
      LocalField.residueNormalizedAbsoluteValue F
        (GeneralLinear.determinant (coveredLeviBlockProjection B σ ((T).projection q) i) : F) := rfl
  have hm : (kpParabolicExponentModulus σ D hn B a q : ℝ≥0) =
      ∏ i, (JacquetLanglands.determinantNorm F (B.size i)
        (kpParabolicBlockProjection σ D hn B i q) : ℝ≥0) ^ a i := by
    simp only [kpParabolicExponentModulus, MonoidHom.finsetProd_apply, MonoidHom.comp_apply,
      Units.coe_prod, Units.coe_map, NNReal.rpowMonoidHom_apply]
  rw [← NNReal.coe_rpow, hm, ← NNReal.finsetProd_rpow, NNReal.coe_prod]
  apply congrArg Complex.ofReal
  apply Finset.prod_congr rfl
  intro i _
  rw [← h i, ← NNReal.coe_rpow, ← NNReal.rpow_mul, mul_comm (a i) s]

/-- The full preimage of the integral group provides an Iwasawa height for the
covered standard parabolic and the given block exponents. -/
def kpExponentHeight (hr : 0 < r) (a : Fin B.length → ℝ) :
    letI := D.topology
    Induction.IwasawaHeight (T).P := by
  letI := D.topology
  letI := D.isTopologicalGroup
  letI : T2Space F := LocalFieldTopology.t2Space F
  letI : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let K := (kpIntegralOpenSubgroup (F := F) hr).comap (projection σ) D.continuous_projection
  have hK : IsCompact (K : Set σ.Extension) := by
    change IsCompact (projection σ ⁻¹' (kpIntegralOpenSubgroup (F := F) hr : Set (GeneralLinear r F)))
    rw [coe_kpIntegralOpenSubgroup hr]
    exact (isProperMap_projection σ D hn).isCompact_preimage
      (AllField.Parabolic.isCompact_integralRange (LocalFieldData.ofInstances F) r)
  refine ⟨K, hK, ?_, kpParabolicExponentModulus σ D hn B a, ?_⟩
  · intro g
    obtain ⟨k, hk, htri⟩ := GeneralLinear.Iwasawa.exists_mul_upperTriangular (ValuativeRel.valuation F) r (projection σ g)
    obtain ⟨y, hy⟩ := projection_surjective σ k⁻¹
    have hyK : y ∈ K := by
      change projection σ y ∈ (kpIntegralOpenSubgroup (F := F) hr : Set (GeneralLinear r F))
      rw [hy, coe_kpIntegralOpenSubgroup hr]
      exact inv_mem hk
    have hq : g * y⁻¹ ∈ (T).P := by
      change projection σ (g * y⁻¹) ∈ B.parabolic F
      rw [map_mul, map_inv, hy, inv_inv]
      exact B.mem_parabolic_of_isUpperTriangular _ htri
    exact ⟨⟨g * y⁻¹, hq⟩, ⟨y, hyK⟩, (inv_mul_cancel_right g y).symm⟩
  · intro p hp
    have hK' : IsCompact (K.toSubgroup.subgroupOf (T).P : Set (T).P) := by
      change IsCompact (Subtype.val ⁻¹' (K : Set σ.Extension) : Set (T).P)
      exact (T).closed_P.isClosedEmbedding_subtypeVal.isCompact_preimage hK
    have hdet (i : Fin B.length) :
        JacquetLanglands.determinantNorm F (B.size i) (kpParabolicBlockProjection σ D hn B i p) = 1 := by
      let ν := (JacquetLanglands.determinantNorm F (B.size i)).comp (kpParabolicBlockProjection σ D hn B i)
      have hc : Continuous (kpParabolicBlockProjection σ D hn B i) :=
        (continuous_apply i).comp ((continuous_coveredLeviBlockProjection σ D B).comp
          (continuous_kpParabolicTriple_projection σ D hn B))
      have hν : IsOpen (ν.ker : Set (T).P) := (JacquetLanglands.isOpen_determinantNorm_ker F (B.size i)).preimage hc
      exact PositiveCharacter.eq_one_on_compact ν hν (K.toSubgroup.subgroupOf (T).P) hK' ⟨p, hp⟩
    simp [kpParabolicExponentModulus, hdet]

end Langlands.KazhdanPatterson
