import Langlands.Covering.KazhdanPatterson.KPLeviNormalizedTensor
import Langlands.Covering.KazhdanPatterson.KPLeviLevelRatio
import Langlands.Covering.KazhdanPatterson.KPCoverStandardTest
import Langlands.Covering.KazhdanPatterson.KPTameSphericalCharacter

/-! # Induced spherical lines and independence of the uniformizer -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open _root_.MeasureTheory Correspondence Langlands.Unramified
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

/-- Evaluation at the identity on the tame fixed vectors of normalized
induction from any standard covered Levi. -/
def kpLeviInducedFixedEquiv
    {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (B : BlockShape r) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (Y : letI := D.topology; GenuineSmoothRep.{0,0,0} (leviPreimageCoefficientInclusion B σ) ε) :
    letI := D.topology
    fixedVectors (((kpNormalizedInduction σ D hn ε B).obj Y).obj.representation) D.lift.range ≃ₗ[ℂ]
      fixedVectors Y.obj.representation (D.lift.range.comap (leviPreimage B σ).subtype) := by
  letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  letI := D.topology
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let T := kpParabolicTriple σ D hn B
  exact ClosedSemidirect.fixedVectorsEvalEquiv (ClosedSemidirect.trivialRadicalCharacter T)
    (kpLiftOpenSubgroup σ D) hD.compact_open.1 (exists_kpParabolic_mul_lift B hD)
    (kpLeviProjection_mem_lift B hD) (fun _ _ => rfl) Y.obj

variable {σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn) {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  (hσ : ∀ a b : Fin (r+1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  {ϖ π : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hπ : IsUniformizingElement (ValuativeRel.valuation F) π)

include hϖ hπ in
private theorem tuple_mul_unit (i : Fin (r+2)) :
    ∃ u : Fin (r+1) → Fˣ, (∀ j, u j ∈ FML.unitGroup F) ∧
      kpStandardTuple r π i = kpStandardTuple r ϖ i * u := by
  have hu : ϖ⁻¹ * π ∈ FML.unitGroup F := by
    rw [FML.mem_unitGroup_iff_ord_eq_zero, Units.val_mul, Units.val_inv_eq_inv_val,
      FML.ord_mul, AddValuation.map_inv,ord_eq_one_of_isUniformizingElement hϖ,
      ord_eq_one_of_isUniformizingElement hπ]
    norm_num
  refine ⟨kpStandardTuple r (ϖ⁻¹ * π) i, fun j => ?_,?_⟩
  · unfold kpStandardTuple
    split
    · exact hu
    · exact one_mem _
  · funext j
    simp only [Pi.mul_apply,kpStandardTuple]
    split <;> simp

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hσ in
private theorem section_mul_pow (a u : Fin (r+1) → Fˣ) :
    sectionMap σ (diagonalUnits ((a * u) ^ n)) =
      sectionMap σ (diagonalUnits (a ^ n)) * sectionMap σ (diagonalUnits (u ^ n)) := by
  apply NormalizedTwoCocycle.Extension.ext
  · change 1 = 1 * 1 * σ (diagonalUnits (a ^ n), diagonalUnits (u ^ n))
    have hp (x : rootsOfUnity n F) : x ^ n = 1 := Subtype.ext x.property
    rw [hσ,map_pow (torusPairing H c (a ^ n)) u n,hp,one_mul,one_mul]
  · change diagonalUnits ((a * u) ^ n) = diagonalUnits (a ^ n) * diagonalUnits (u ^ n)
    rw [mul_pow,map_mul]

include hσ hϖ hπ in
/-- The power double cosets and both half modulus factors are invariant
under a change of uniformizer. -/
theorem kpCoverStandardTest_uniformizer :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := D.t2Space
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (i : Fin (r+2)),
      kpCoverStandardTest σ μ (kpLiftOpenSubgroup σ D) (isCompact_kpLiftOpenSubgroup hD) π i =
      kpCoverStandardTest σ μ (kpLiftOpenSubgroup σ D) (isCompact_kpLiftOpenSubgroup hD) ϖ i := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := D.t2Space
  intro _ _ μ _ i
  obtain ⟨u,hu,he⟩ := tuple_mul_unit hϖ hπ i
  let a := kpStandardTuple r ϖ i
  have hm (k : ℕ) : kpDiagonalHalfModulus F ((a * u) ^ k) = kpDiagonalHalfModulus F (a ^ k) := by
    simpa only [show (fun _ : Fin (r+1) => (1 : Fˣ)) = 1 from rfl,mul_one] using
      kpDiagonalHalfModulus_mul_scalar_units_pow a u 1 k hu
  have hm1 := hm 1
  simp only [pow_one] at hm1
  dsimp only [kpCoverStandardTest]
  rw [he,hm,hm1,section_mul_pow hσ]
  congr 1
  apply Hecke.HeckeAlgebra.Corner.doubleCoset_eq_of_mem
  exact (Hecke.TestFunction.mem_doubleCosetSet _ _ _).mpr
    ⟨1,one_mem _,_,sectionMap_diagonalUnits_mem_range σ D hn hD
      (t := u ^ n) (fun j => pow_mem (hu j) n), by rw [one_mul]⟩

include hσ hϖ hπ in
/-- Uniformizers give identical standard parameters on a fixed spherical line. -/
theorem kpCoverStandardParameter_uniformizer {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ σ.Extension V) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (ha : IsAdmissible τ)
      (hd : Module.finrank ℂ (fixedVectors τ D.lift.range) = 1),
      kpCoverStandardParameter σ μ (kpLiftOpenSubgroup σ D) (isCompact_kpLiftOpenSubgroup hD) π τ ha hd E =
      kpCoverStandardParameter σ μ (kpLiftOpenSubgroup σ D) (isCompact_kpLiftOpenSubgroup hD) ϖ τ ha hd E := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro _ _ μ _ ha hd
  apply eq_of_standardHeckeScalar_eq E
  intro i
  let L := kpLiftOpenSubgroup σ D
  have hl := isCompact_kpLiftOpenSubgroup hD
  exact (kpCoverStandardParameter_spec σ μ L hl π τ ha hd E i).trans
    ((congrArg (kpSphericalCornerCharacter μ τ ha L hl hd)
      (kpCoverStandardTest_uniformizer hD hσ hϖ hπ μ i)).trans
        (kpCoverStandardParameter_spec σ μ L hl ϖ τ ha hd E i).symm)

end Langlands.KazhdanPatterson
