import Langlands.BaseChange.CyclicCenteredSteinbergTrace
import Langlands.BaseChange.ParahoricOrderSliceTrace
import Langlands.BaseChange.SteinbergSliceTrace

/-! # Index-normalized ordinary Steinberg traces on parahoric order slices -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko BushnellKutzko.SplitTypeJacquet GeneralLinear HarmonicAnalysis Hecke
  Iwasawa JacquetLanglands MeasureTheory RotationCosetTables Unramified ValuativeRel
open Conductor.UnramifiedPrincipalSeries (ord valuation_eq_pow_ord)
open CyclicCenteredSteinberg CyclicCenteredSteinbergTrace
open Classical
open scoped ENNReal

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n

private local instance (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier n

variable {m : ℕ} {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
  (hϖ : IsUniformizingElement (valuation F.Carrier)
    (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
  (μ : Measure (GeneralLinear (m + 1) F.Carrier)) [μ.IsHaarMeasure]

/-- In the normalization `μ(K) = 1`, the full order slice has ordinary
Steinberg trace one for the singleton shape and nonnegative order, and zero otherwise. -/
def SteinbergOrderSliceTraceStatement : Prop :=
  μ (standardMaximalCompact F.Carrier (m + 1)) = 1 →
    ∀ (B : BlockShape (m + 1)) (a : F.Carrierˣ),
      Character.distribution μ (steinberg.{u, v} F m).representation
        (steinberg_properties F m).2.isAdmissible (parahoricOrderSliceTest B a) =
          if B = BlockShape.singletons (m + 1) ∧ 0 ≤ ord hϖ a then 1 else 0

theorem steinbergOrderSliceTrace : SteinbergOrderSliceTraceStatement.{u, v} F hπ hϖ μ := by
  classical
  intro hμ B a
  obtain ⟨S, hS, hSi, hSc, htrace⟩ :=
    steinbergSliceTrace.{u, v} p F F.canonicalTopologicalData m
  obtain ⟨e⟩ := nonempty_equiv_steinberg_of_ellipticCharacter.{u, v, max u v} F m S hS hSi hSc
  let f := TestFunction.characteristic (isClopen_parahoricOrderSlice B a)
    (isCompact_parahoricOrderSlice B a)
  have hf (x : GeneralLinear (m + 1) F.Carrier) :
      f x = if InOrd (blkOf B) x.val ∧ valuation F.Carrier x.val.det =
        valuation F.Carrier (π : F.Carrier) ^ ord hϖ a then 1 else 0 := by
    rw [TestFunction.characteristic_apply, Set.indicator_apply]
    apply if_congr ?_ rfl rfl
    change (InOrd (blkOf B) x.val ∧ valuation F.Carrier x.val.det =
      valuation F.Carrier (a : F.Carrier)) ↔ _
    rw [valuation_eq_pow_ord hϖ a]
    rfl
  rw [← Character.distribution_eq_of_equiv μ hS.isAdmissible
    (steinberg_properties F m).2.isAdmissible e]
  let J := J0 F.Carrier (blkOf B)
  let K := standardMaximalCompact F.Carrier (m + 1)
  change Character.distribution μ S.representation hS.isAdmissible
    ((J.relIndex K : ℂ) • f) = _
  rw [map_smul, htrace π hπ μ B (ord hϖ a) f hf]
  split_ifs
  · have hJ : IsOpen (J : Set (GeneralLinear (m + 1) F.Carrier)) :=
      isOpen_J0_blk hπ B
    have hJK : J ≤ K := by
      intro g hg
      change g ∈ standardMaximalCompact F.Carrier (m + 1)
      rw [standardMaximalCompact, Langlands.GeneralLinearGroup.mem_integralSubgroup]
      simpa only [mem_Kint_iff, Valuation.mem_integer_iff] using J0_le_Kint (blkOf B) hg
    have hfin : J.relIndex K ≠ 0 :=
      relIndex_ne_zero_of_isCompact (isCompact_standardMaximalCompact F.Carrier _) hJ
    have hv := HarishChandraSchwartz.measure_eq_inv_relIndex μ hJK hJ.measurableSet hfin hμ
    change (J.relIndex K : ℂ) * (μ.real (J : Set _) : ℂ) = 1
    rw [Measure.real, hv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hfin)
  · exact smul_zero _

/-- An unramified determinant twist multiplies the normalized trace by its
value on the determinant slice. -/
theorem steinbergTwistOrderSliceTrace
    (hμ : μ (standardMaximalCompact F.Carrier (m + 1)) = 1)
    (χ : F.Carrierˣ →* ℂˣ)
    (hχ : ∀ a : F.Carrierˣ, valuation F.Carrier (a : F.Carrier) = 1 → χ a = 1)
    (hloc : IsLocallyConstant fun g : GeneralLinear (m + 1) F.Carrier =>
      (χ (determinant g) : ℂ))
    (htw : IsAdmissible (twist (χ.comp determinant) (steinberg.{u, v} F m).representation))
    (B : BlockShape (m + 1)) (a : F.Carrierˣ) :
    Character.distribution μ (twist (χ.comp determinant) (steinberg.{u, v} F m).representation)
      htw (parahoricOrderSliceTest B a) =
        if B = BlockShape.singletons (m + 1) ∧ 0 ≤ ord hϖ a then (χ a : ℂ) else 0 := by
  rw [distribution_twist_parahoricOrderSliceTest _ (steinberg_properties F m).2.isAdmissible
    χ hχ hloc htw μ B a, steinbergOrderSliceTrace F hπ hϖ μ hμ B a]
  split_ifs <;> simp

end Langlands.BaseChange
