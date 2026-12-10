import Langlands.BaseChange.StandardIwahoriTemperedSteinbergProduct
import Langlands.BaseChange.SteinbergRotationCosetTwist
import Langlands.BushnellKutzko.ConductorUpperBound
import Langlands.LocalField.SmoothCharacterNormProof

/-! # Uniqueness of the unramified Steinberg parameter -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko BushnellKutzko.SplitTypeJacquet GeneralLinear HarmonicAnalysis
  JacquetLanglands MeasureTheory RotationCosetTables SubfieldOrbitalDescent Unramified ValuativeRel
open CyclicCenteredSteinberg

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

private local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T).generalLinearLocallyCompactSpace n

private local instance (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier n

private theorem basicRotationTrace (d : ℕ) {π : 𝒪[F.Carrier]} (hπ : Irreducible π) :
    Character.distribution (sphericalHaar F d) (steinberg.{u,v} F d).representation
      (steinberg_properties F d).2.isAdmissible
      (rotationCosetTest hπ (BlockShape.singletons (d + 1)) 1) = (-1 : ℂ) ^ d := by
  classical
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let μ := sphericalHaar F d
  let B := BlockShape.singletons (d + 1)
  let f := normalizedRotationTest hπ B μ 1
  let c : ℂ := (-1) ^ d
  have hμ : μ (standardMaximalCompact F.Carrier (d + 1)) = 1 := by
    rw [← sphericalHaar_self F d]
    congr 1
    ext g
    exact (Conductor.mem_integralSubgroup _ d g).symm
  rw [← normalizedRotationTest_eq_rotationCosetTest hπ μ hμ B 1]
  change Character.distribution μ _ _ f = c
  have htrace : Character.distribution μ (steinberg.{u,v} F d).representation
      (steinberg_properties F d).2.isAdmissible f = (c • Distribution.ofMeasure μ) f := by
    apply eq_of_hasLocalValue_of_support μ _ _ f
    intro x hx
    let j := (iwahoriRotation hπ d)⁻¹ * x
    have hj : j ∈ J0 F.Carrier (blkOf B) := by
      by_contra h
      apply hx
      rw [normalizedRotationTest_apply, rotationCosetIndicator, zpow_one, ite_eq_right h, mul_zero]
    obtain ⟨_, _, _, hEll⟩ := iwahoriRotationElliptic F.Carrier π hπ d j hj
    have hxEll : IsRegularElliptic x := by simpa only [j, mul_inv_cancel_left] using hEll
    exact ⟨c, steinberg_ellipticCharacter F d x hxEll μ, Set.univ, isOpen_univ, Set.mem_univ _,
      fun φ _ => rfl⟩
  change _ = c * ∫ x, f x ∂μ at htrace
  rw [integral_normalizedRotationTest, mul_one] at htrace
  exact htrace

/-- Equivalent determinant twists of the centered Steinberg in positive rank
have the same uniformizer parameter. -/
def SteinbergUnramifiedParameterUniquenessStatement : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) {z w : ℂˣ},
    (unramifiedSteinbergFactor.{u,v} F z n hn).representation.Equiv
      (unramifiedSteinbergFactor.{u,v} F w n hn).representation → z = w

theorem unramifiedSteinbergParameter_eq_of_equiv :
    SteinbergUnramifiedParameterUniquenessStatement.{u,v} F := by
  intro n hn z w e
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F.Carrier]
  let S := steinberg.{u,v} F d
  let μ := sphericalHaar F d
  let f := rotationCosetTest hπ (BlockShape.singletons (d + 1)) 1
  let hS := (steinberg_properties F d).2.isAdmissible
  have hadm (a : ℂˣ) :
      IsAdmissible (unramifiedSteinbergFactor.{u,v} F a (d + 1) hn).representation :=
    (isAdmissible_twist_iff _ S.representation
      ((T).isOpen_ker_determinantUnramifiedCharacter (d + 1) a)).2 hS
  have htrace (a : ℂˣ) :
      Character.distribution μ _ (hadm a) f = (a : ℂ) * (-1 : ℂ) ^ d := by
    have hχ (b : F.Carrierˣ) (hb : valuation F.Carrier (b : F.Carrier) = 1) :
        (T).unramifiedCharacter a b = 1 := by
      rw [(T).unramifiedCharacter_apply,
        ((T).ord_eq_zero_iff_normalizedAbs b).2
          (((T).normalizedAbs_eq_one_iff_valuation_eq_one _).2 hb), zpow_zero]
    change Character.distribution μ
      (twist (((T).unramifiedCharacter a).comp determinant) S.representation) (hadm a)
      (rotationCosetTest hπ (BlockShape.singletons (d + 1)) 1) = _
    rw [distribution_twist_rotationCosetTest hπ ((T).unramifiedCharacter a) hχ
      S.representation hS (hadm a) μ (BlockShape.singletons (d + 1)) 1,
      basicRotationTrace F d hπ, (T).unramifiedCharacter_apply,
      Units.val_mk0, ord_coe_of_irreducible F hπ, zpow_one, zpow_one]
  have he := DFunLike.congr_fun (Character.distribution_eq_of_equiv μ (hadm z) (hadm w) e) f
  rw [htrace z, htrace w] at he
  exact Units.ext (mul_right_cancel₀ (pow_ne_zero d (neg_ne_zero.mpr one_ne_zero)) he)

end Langlands.BaseChange
