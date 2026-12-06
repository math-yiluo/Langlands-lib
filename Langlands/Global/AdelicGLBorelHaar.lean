import Langlands.Global.AdelicGLBorelBandCover
import Langlands.Global.AdelicGLTopology
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.RankinSelberg.AdelicDiagonalUnipotentModulus
import Langlands.Group.GL.ParabolicQuotient
import Langlands.Group.GL.UpperUnipotentEntryCoordinates
import Langlands.Representation.Aubert.General.SemidirectModularCharacter

/-! # Diagonal Haar modulus of the adelic upper triangular group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.PrimitiveAdelicHeight

open GeneralLinear NumberField Set
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Aubert.General
open Langlands.Global.RankinSelbergGlobal.AdelicDiagonalUnipotentModulus
open Langlands.Global.RankinSelbergGlobal.UnipotentConjugationModulus
open scoped NNReal ENNReal Pointwise

universe u

variable (F : Type u) [Field F] [NumberField F] (r : ℕ)

local notation "R" => Adeles F
local notation "G" => AdelicGL F r
local notation "B" => upperTriangularSubgroup r R
local notation "S₁" => BlockShape.singletons r
local notation "P" => BlockShape.parabolic S₁ R
local notation "M" => BlockShape.leviSubgroup S₁ R
local notation "U" => BlockShape.unipotentSubgroup S₁ R

local instance : T2Space R := adeles_t2Space F
local instance : LocallyCompactSpace R := adeles_locallyCompactSpace F
local instance : SecondCountableTopology (AdeleRing (𝓞 F) F) := adeles_secondCountableTopology F
local instance : SecondCountableTopology (Matrix (Fin r) (Fin r) (AdeleRing (𝓞 F) F)) :=
  inferInstanceAs (SecondCountableTopology (Fin r → Fin r → AdeleRing (𝓞 F) F))
local instance : SecondCountableTopology G := by
  have : SecondCountableTopology (Matrix (Fin r) (Fin r) (AdeleRing (𝓞 F) F))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
local instance : LocallyCompactSpace B := (isClosed_adelicUpperTriangular F r).locallyCompactSpace
local instance : LocallyCompactSpace P := (BlockShape.isClosed_parabolic S₁ R).locallyCompactSpace
local instance : LocallyCompactSpace M := (BlockShape.isClosed_leviSubgroup S₁ R).locallyCompactSpace
local instance : LocallyCompactSpace U := (BlockShape.isClosed_unipotentSubgroup S₁ R).locallyCompactSpace
local instance : LocallyCompactSpace (GeneralLinear.upperUnipotent r R) :=
  UpperUnipotent.locallyCompactSpace
local instance (Q : Subgroup G) : MeasurableSpace Q := borel _
local instance (Q : Subgroup G) : BorelSpace Q := ⟨rfl⟩

private theorem borel_eq_singletons_parabolic : B = P := by
  ext g
  exact (BlockShape.singletons_mem_parabolic_iff R g).symm

private theorem singletonSemidirect : IsSemidirectDecomposition P M U := by
  refine ⟨BlockShape.leviSubgroup_le_parabolic S₁ R, BlockShape.unipotentSubgroup_le_parabolic S₁ R, ?_, ?_⟩
  · intro p hp
    change p ∈ (P : Set G) at hp
    rw [BlockShape.parabolic_eq_levi_mul_unipotent S₁ R] at hp
    obtain ⟨m, hm, v, hv, rfl⟩ := hp
    exact (Subgroup.normalizer (U : Set G)).mul_mem
      (BlockShape.leviSubgroup_le_normalizer_unipotentSubgroup S₁ R hm) (Subgroup.le_normalizer hv)
  · apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · rw [Subgroup.disjoint_def]
      intro p hm hu
      apply Subtype.ext
      exact (show (p : G) ∈ (⊥ : Subgroup G) by
        rw [← BlockShape.leviSubgroup_inf_unipotentSubgroup S₁ R]
        exact ⟨hm, hu⟩)
    · apply Set.eq_univ_of_forall
      intro p
      have hp : (p : G) ∈ (P : Set G) := p.property
      rw [BlockShape.parabolic_eq_levi_mul_unipotent S₁ R] at hp
      obtain ⟨m, hm, v, hv, hmv⟩ := hp
      exact ⟨⟨m, BlockShape.leviSubgroup_le_parabolic S₁ R hm⟩, hm,
        ⟨v, BlockShape.unipotentSubgroup_le_parabolic S₁ R hv⟩, hv, Subtype.ext hmv⟩

private theorem continuous_singletonSemidirectProjection :
    Continuous (singletonSemidirect F r).projection := by
  have h (p : P) : (singletonSemidirect F r).projection p =
      BlockShape.leviEquiv S₁ R (BlockShape.leviProjection S₁ R p) := by
    rw [IsSemidirectDecomposition.projection_eq_iff]
    let m := BlockShape.leviInParabolic S₁ R (BlockShape.leviProjection S₁ R p)
    have hv : m⁻¹ * p ∈ BlockShape.unipotentRadical S₁ R := by
      change BlockShape.leviProjection S₁ R (m⁻¹ * p) = 1
      simp [m]
    exact ⟨m⁻¹ * p, hv, rfl⟩
  exact ((BlockShape.leviEquivContinuous S₁ R).continuous.comp
    (BlockShape.leviProjectionContinuous S₁ R).continuous).congr (fun p => (h p).symm)

private theorem singletonLevi_commute (a b : M) : Commute a b := by
  apply (BlockShape.leviEquiv S₁ R).symm.injective
  simp only [map_mul]
  funext i
  apply Units.ext
  ext j k
  fin_cases j
  fin_cases k
  simp only [Pi.mul_apply, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
  exact mul_comm _ _

private theorem singletonLevi_modularCharacter (m : M) : modularCharacter m = 1 := by
  rw [modularCharacter_eq_innerConjugation]
  have h : innerConjugation m = ContinuousMulEquiv.refl M := by
    apply ContinuousMulEquiv.ext
    intro b
    change m * b * m⁻¹ = b
    rw [(singletonLevi_commute F r m b).eq, mul_assoc, mul_inv_cancel, mul_one]
  rw [h, mulEquivHaarChar_refl]

private theorem diagonal_unipotent_haarChar (d : Fin r → Ideles F)
    (a : (Subgroup.normalizer (GeneralLinear.upperUnipotent r R : Set G)))
    (ha : (a : G) = GroupScheme.GeneralLinear.diagonalMatrixUnits R d) :
    mulEquivHaarChar (HaarModulus.normalizerConj (GeneralLinear.upperUnipotent r R) a) =
      (diagonalModulus F r d : ℝ≥0) := by
  classical
  let : MeasurableSpace R := borel _
  let : BorelSpace R := ⟨rfl⟩
  let : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  let s (ij : UpperEntryPair r) := d ij.1.1 * (d ij.1.2)⁻¹
  have hconj (v : GeneralLinear.upperUnipotent r R) (ij : UpperEntryPair r) :
      upperEntryCoordinates r (HaarModulus.normalizerConj (GeneralLinear.upperUnipotent r R) a v) ij =
        (s ij : R) * upperEntryCoordinates r v ij := by
    simp only [upperEntryCoordinates_apply]
    change ((a : G) * (v : G) * (a : G)⁻¹).val ij.1.1 ij.1.2 = _
    rw [ha, ← map_inv]
    simp only [Units.val_mul, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.inv_apply, s]
    ring
  rw [mulEquivHaarChar_eq_prod_of_rankTriangular
    (addHaar : Measure R) (fun ij : UpperEntryPair r => ij.1.2.val - ij.1.1.val)
    (upperEntryCoordinates r) (fun g i x y h => upperEntryTranslation_depends g i x y h) _
    (fun ij x => (s ij : R) * x) (fun _ => (continuous_const.mul continuous_id).measurable)
    (fun ij => addEquivAddHaarChar (ContinuousAddEquiv.mulLeft (s ij)))
    (fun ij => addEquivAddHaarChar_smul_map _ (ContinuousAddEquiv.mulLeft (s ij))) hconj,
    diagonalModulus_coe]
  simp_rw [addEquivAddHaarChar_mulLeft_eq_full F]
  let e : UpperEntryPair r ≃ UpperIndex r :=
    ⟨fun ij => ⟨ij.1.1, ⟨ij.1.2, ij.2⟩⟩, fun ij => ⟨(ij.1, ij.2.1), ij.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact Fintype.prod_equiv e _ _ fun _ => rfl

private theorem modularCharacter_eq_of_subgroup_eq {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] {Q Q' : Subgroup H}
    [LocallyCompactSpace Q] [LocallyCompactSpace Q'] (h : Q = Q')
    {q : Q} {q' : Q'} (he : (q : H) = q') :
    modularCharacter q = modularCharacter q' := by
  subst Q'
  congr 1
  exact Subtype.ext he

private theorem normalizer_haarChar_eq_of_subgroup_eq {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] {Q Q' : Subgroup H}
    [LocallyCompactSpace Q] [LocallyCompactSpace Q'] (h : Q = Q')
    (a : Subgroup.normalizer (Q : Set H)) (a' : Subgroup.normalizer (Q' : Set H))
    (he : (a : H) = a') :
    letI : MeasurableSpace Q := borel _
    letI : BorelSpace Q := ⟨rfl⟩
    letI : MeasurableSpace Q' := borel _
    letI : BorelSpace Q' := ⟨rfl⟩
    mulEquivHaarChar (HaarModulus.normalizerConj Q a) =
      mulEquivHaarChar (HaarModulus.normalizerConj Q' a') := by
  subst Q'
  obtain rfl : a = a' := Subtype.ext he
  rfl

/-- In the adelic upper triangular group the modular character on diagonal
ideles is the product of their positive-root norms. -/
def AdelicBorelDiagonalModularCharacterStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (r : ℕ) (d : Fin r → Ideles F),
    modularCharacter (borelDiagonal F r d) =
      (diagonalModulus F r d : ℝ≥0)

theorem adelicBorelDiagonal_modularCharacter (d : Fin r → Ideles F) :
    modularCharacter (borelDiagonal F r d) = (diagonalModulus F r d : ℝ≥0) := by
  let m₀ := BlockShape.singletonLevi R d
  let m : M := BlockShape.leviEquiv S₁ R m₀
  have hm : (m : G) = GroupScheme.GeneralLinear.diagonalMatrixUnits R d := by
    apply Units.ext
    exact BlockShape.leviEmbedding_singletonLevi_val R d
  let h := singletonSemidirect F r
  let p : P := ⟨m, h.levi_le m.property⟩
  have hp : modularCharacter (borelDiagonal F r d) = modularCharacter p := by
    apply modularCharacter_eq_of_subgroup_eq (borel_eq_singletons_parabolic F r)
    exact hm.symm
  rw [hp]
  change modularCharacter (⟨m, h.levi_le m.property⟩ : P) = _
  rw [h.modularCharacter_levi (continuous_singletonSemidirectProjection F r),
    singletonLevi_modularCharacter, one_mul]
  let a : Subgroup.normalizer (U : Set G) := ⟨m, h.levi_le_normalizer m.property⟩
  change mulEquivHaarChar (HaarModulus.normalizerConj U a) = _
  have hu : U = GeneralLinear.upperUnipotent r R := BlockShape.singletons_unipotentSubgroup R
  let a' : Subgroup.normalizer (GeneralLinear.upperUnipotent r R : Set G) :=
    ⟨a, hu ▸ a.property⟩
  rw [normalizer_haarChar_eq_of_subgroup_eq hu a a' rfl]
  exact diagonal_unipotent_haarChar F r d a' hm

theorem adelicBorelDiagonalModularCharacter :
    AdelicBorelDiagonalModularCharacterStatement.{u} :=
  fun F _ _ r d => adelicBorelDiagonal_modularCharacter F r d

/-- Right translation by a diagonal element scales left Haar measure by the
inverse of the positive-root modulus. -/
theorem measure_mul_borelDiagonal [MeasurableSpace B] [BorelSpace B]
    (μ : Measure B) [IsHaarMeasure μ] [InnerRegular μ]
    {S : Set B} (hS : MeasurableSet S) (d : Fin r → Ideles F) :
    μ (S * {borelDiagonal F r d}) = ((diagonalModulus F r d : ℝ≥0) : ℝ≥0∞)⁻¹ * μ S := by
  let a := borelDiagonal F r d
  have ha : a⁻¹ = borelDiagonal F r d⁻¹ := by
    apply Subtype.ext
    exact (map_inv (GroupScheme.GeneralLinear.diagonalMatrixUnits R) d).symm
  change μ (S * {a}) = _
  rw [Set.mul_singleton, Set.image_mul_right,
    ← Measure.map_apply (continuous_mul_const a⁻¹).measurable hS,
    map_right_mul_eq_modularCharacterFun_smul μ, Measure.coe_nnreal_smul_apply]
  change (modularCharacter a⁻¹ : ℝ≥0∞) * μ S = _
  rw [ha, adelicBorelDiagonal_modularCharacter, map_inv, Units.val_inv_eq_inv_val,
    ENNReal.coe_inv (Units.ne_zero _)]

end Langlands.Global.PrimitiveAdelicHeight
