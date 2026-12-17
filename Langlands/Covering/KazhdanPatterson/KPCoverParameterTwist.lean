import Langlands.Covering.KazhdanPatterson.KPCoverStandardTest
import Langlands.Covering.KazhdanPatterson.KPTraceDeterminantDegree
import Langlands.Covering.KazhdanPatterson.KPWeakEquivalence
import Langlands.Representation.Conductor.UnramifiedPrincipalSeries
import Langlands.Representation.Hecke.CharacterTwist
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Unramified.TwistedHeckeScalars

/-! # Twisting the normalized covering parameter -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open Conductor.UnramifiedPrincipalSeries (character character_unit)
open Hecke.HeckeAlgebra.Corner (characterTwist characterTwist_doubleCoset)
open _root_.MeasureTheory Correspondence Langlands.Unramified

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) (z : ℂˣ)

/-- The determinant twist through the projection, with value `z` on a
lift of a matrix whose determinant is the chosen uniformizer. -/
def kpCoverUnramifiedCharacter : σ.Extension →* ℂˣ :=
  kpDeterminantCharacter (projection σ) (character hϖ z)

local notation "ψ" => kpCoverUnramifiedCharacter σ hϖ z

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpCoverUnramifiedCharacter_standard (i : Fin (r+2)) :
    ψ (sectionMap σ (diagonalUnits ((kpStandardTuple r ϖ i) ^ n))) = (z ^ n) ^ i.val := by
  have hd : diagonalDeterminant (kpStandardTuple r ϖ i) = ϖ ^ i.val := by
    rw [diagonalDeterminant_apply]
    simp only [kpStandardTuple]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Fin.card_filter_val_lt,
      min_eq_right (Nat.le_of_lt_succ i.isLt)]
  rw [kpCoverUnramifiedCharacter, kpDeterminantCharacter_apply, projection_sectionMap,
    determinant_diagonalUnits, map_pow, hd, map_pow, map_pow, Conductor.UnramifiedPrincipalSeries.character_uniformizer,
    ← pow_mul, Nat.mul_comm, pow_mul]

omit [IsNonarchimedeanLocalField F] in
theorem kpCoverUnramifiedCharacter_level (D : LocalSplitData (projection σ))
    (hD : D.base.toSubgroup = GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)) :
    D.lift.range ≤ (ψ).ker := by
  rintro _ ⟨k,rfl⟩
  rw [MonoidHom.mem_ker, kpCoverUnramifiedCharacter, kpDeterminantCharacter_apply, D.projects]
  apply character_unit
  apply (mem_unitGroup_iff_valuation _).mp
  exact (QuotientGroup.eq_one_iff (determinant k.val)).mp
    (kpTraceDeterminantDegree.integral (hD ▸ k.property))

variable [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [T2Space σ.Extension]
  [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
  (μ : _root_.MeasureTheory.Measure σ.Extension) [μ.IsHaarMeasure] (K : OpenSubgroup σ.Extension)
  (hK : IsCompact (K : Set σ.Extension)) (hk : K.toSubgroup ≤ (kpCoverUnramifiedCharacter σ hϖ z).ker)

local notation "T" => kpCoverStandardTest σ μ K hK ϖ

theorem kpCoverStandardTest_twist (i : Fin (r+2)) :
    characterTwist K hK μ ψ (fun k => MonoidHom.mem_ker.mp (hk k.property)) (T i) =
      ((z ^ n : ℂˣ) : ℂ) ^ i.val • T i := by
  dsimp only [kpCoverStandardTest]
  rw [map_smul, characterTwist_doubleCoset, kpCoverUnramifiedCharacter_standard,
    Units.val_pow_eq_pow_val, smul_comm]

variable [LocallyCompactSpace σ.Extension] [TotallyDisconnectedSpace σ.Extension]
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ σ.Extension V)
  (ha : IsAdmissible ρ) (hd : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)
  {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)

/-- A determinant twist scales the entries by the `n`-th power of its
uniformizer value, because the normalized tests use power double cosets. -/
theorem kpCoverStandardParameter_twist :
    kpCoverStandardParameter σ μ K hK ϖ (twist ψ ρ)
        ((isAdmissible_twist_iff ψ ρ (Subgroup.isOpen_mono hk K.isOpen)).mpr ha)
        (by rw [fixedVectors_twist_eq_of_le_ker ψ ρ _ hk, hd]) E =
      Eigenvalues.scale (z ^ n) (kpCoverStandardParameter σ μ K hK ϖ ρ ha hd E) := by
  have hl : IsLocallyConstant fun g => (ψ g : ℂ) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    refine ⟨(fun k => x * k) '' (K : Set σ.Extension), isOpenMap_mul_left x _ K.isOpen,
      ⟨1,K.one_mem,mul_one x⟩,?_⟩
    rintro _ ⟨k,hk',rfl⟩
    have he : ψ k = 1 := hk hk'
    dsimp only
    rw [map_mul, he, mul_one]
  apply eq_of_standardHeckeScalar_eq E
  intro i
  rw [standardHeckeScalar_scale, kpCoverStandardParameter_spec, kpCoverStandardParameter_spec,
    kpSphericalCornerCharacter_apply, Character.distribution_twist_weightedTest μ ρ ha ψ hl]
  change kpSphericalCornerCharacter μ ρ ha K hK hd
    (characterTwist K hK μ ψ (fun k => MonoidHom.mem_ker.mp (hk k.property)) (T i)) = _
  rw [kpCoverStandardTest_twist σ hϖ z μ K hK hk i, map_smul, smul_eq_mul]

end Langlands.KazhdanPatterson
