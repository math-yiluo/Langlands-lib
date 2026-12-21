import Langlands.Endoscopy.Weighted.InversionClasses
import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.LinearAlgebra.GMFamiliesTheta
import Langlands.LocalField.CharZeroPadicRealization

/-! # Unit, weight and discriminant for inversion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Inversion
open LocalFieldTheory ValuativeRel GMFamily TopologicalSpace MeasureTheory QuotientIntegration
open scoped Topology

universe u
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem K_eq : K F = FML.unitGroup F := by
  unfold K O
  rw [localIntegerValuation_valuationSubring_eq]
  rw [localCompleteDVF_valuation_eq]
  rfl

private theorem sphere :
    IsClopen {x : F | valuation F x = 1} := by
  simpa only [Valuation.restrict_eq_one_iff] using
    (Valuation.isClopen_sphere (v := valuation F) one_ne_zero)

theorem open_K : IsOpen (K F : Set Fˣ) := by
  have h : (K F : Set Fˣ) = Units.val ⁻¹' {x : F | valuation F x = 1} := by
    rw [K_eq]
    ext x
    exact Valuation.mem_unitGroup_iff F (valuation F) x
  rw [h]
  exact (sphere F).isOpen.preimage Units.continuous_val

theorem compact_K : IsCompact (K F : Set Fˣ) := by
  rw [K_eq, Units.isEmbedding_val₀.isCompact_iff]
  have h : Units.val '' (FML.unitGroup F : Set Fˣ) = {x : F | valuation F x = 1} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (Valuation.mem_unitGroup_iff F (valuation F) u).mp hu
    · intro hx
      change valuation F x = 1 at hx
      let u := Units.mk0 x (show x ≠ 0 by intro h; simp [h] at hx)
      exact ⟨u, (Valuation.mem_unitGroup_iff F (valuation F) u).mpr hx, rfl⟩
  rw [h]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall F 1).of_isClosed_subset
    (sphere F).isClosed fun _ hx => le_of_eq hx

def unit : TwistedUnit (twist F) where
  K := K F
  isOpen := open_K F
  isCompact := compact_K F
  origin := 1
  normalizes := by
    change (fun k : Fˣ => k * 1) '' (K F : Set Fˣ) = (fun k : Fˣ => 1 * k⁻¹) '' (K F : Set Fˣ)
    ext x
    simp

theorem unit_test (x : Fˣ) :
    (unit F).test (twist F) x = (K F : Set Fˣ).indicator (fun _ => (1 : ℂ)) x := by
  change ((fun k : Fˣ => k * 1) '' (K F : Set Fˣ)).indicator _ x = _
  simp

theorem weight :
    twistedWeight (∅ : Finset ℝ) ⊥ (fun _ => 0) = 1 := by
  let a : Submodule ℝ ℝ := ⊥
  have hp : parabolics ∅ a = {∅} := by
    ext P
    simp [parabolics, Finset.mem_filter, GMFamily.IsRegular, posSet, a]
  have ht (Λ : StrongDual ℝ a) : theta a ∅ Λ = 1 := by
    have _ : IsEmpty ↥(simpleRoots a ∅) := by
      rw [show simpleRoots a ∅ = ∅ by simp [simpleRoots, restrictedRoots]]
      exact ⟨fun i => Finset.notMem_empty _ i.property⟩
    exact thetaOf_isEmpty a _ Λ
  have hr : weightRegular ∅ a = Set.univ := by
    ext Λ
    simp [weightRegular, hp, ht]
  have hc : cM ∅ a (heightFamily a (fun _ => 0)) = fun _ => 1 := by
    ext Λ
    simp [cM, hp, ht, heightFamily]
  unfold twistedWeight
  rw [hr, hc, nhdsWithin_univ]
  exact tendsto_const_nhds.limUnder_eq

def level : PositiveCompacts Fˣ where
  carrier := K F
  isCompact' := compact_K F
  interior_nonempty' := by
    rw [(open_K F).interior_eq]
    exact ⟨1, (K F).one_mem⟩

section Measures

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]

def dg : Measure Fˣ := Measure.haarMeasure (level F)

theorem mass : dg F (K F : Set Fˣ) = 1 := Measure.haarMeasure_self (K₀ := level F)

variable [MeasurableSpace (LeftQuotient (⊥ : Subgroup Fˣ))]
  [BorelSpace (LeftQuotient (⊥ : Subgroup Fˣ))]

theorem measures :
    UnitQuotientMeasures (twist F) (unit F) ⊥ (dg F) (Measure.dirac 1)
      (trivialQuotientMeasure (dg F)) := by
  let _ : (dg F).IsHaarMeasure := by unfold dg; infer_instance
  let _ : (dg F).Regular := Measure.regular_haarMeasure (K₀ := level F)
  let _ : (dg F).IsMulRightInvariant := ⟨fun g => by
    simp_rw [mul_comm _ g]
    exact map_mul_left_eq_self (dg F) g⟩
  have hd : (Measure.dirac (1 : (⊥ : Subgroup Fˣ))).IsHaarMeasure := by
    refine { map_mul_left_eq_self := ?_, open_pos := ?_ }
    · intro g
      rw [Subsingleton.elim g 1]
      simpa only [one_mul] using
        (Measure.map_id' (μ := Measure.dirac (1 : (⊥ : Subgroup Fˣ))))
    · rintro U ho ⟨g, hg⟩
      rw [Subsingleton.elim g 1] at hg
      rw [Measure.dirac_apply' _ ho.measurableSet, Set.indicator_of_mem hg]
      exact one_ne_zero
  refine ⟨by simp, inferInstance, hd, mass F, trivialQuotientMeasure_isCompatible _ ?_⟩
  exact ne_of_apply_ne (fun μ : Measure Fˣ => μ (K F : Set Fˣ)) (by simp [mass])

end Measures

variable [CharZero F]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem discriminant : twistedDiscriminant F (LinearEquiv.neg F : F ≃ₗ[F] F) = 2 := by
  let D : Module.End F F := 1 - (LinearEquiv.neg F : F ≃ₗ[F] F).toLinearMap
  have hv (x : F) : D x = 2 * x := by simp [D, two_mul, sub_eq_add_neg]
  have hk : LinearMap.ker D = ⊥ := by
    ext x
    simp [LinearMap.mem_ker, hv]
  have hu : Module.finrank F (F ⧸ LinearMap.ker D) = 1 := by
    have hz : Module.finrank F (LinearMap.ker D) = 0 := by rw [hk]; simp
    simpa only [hz, add_zero, Module.finrank_self] using
      (LinearMap.ker D).finrank_quotient_add_finrank
  let h : LinearMap.ker D ≤ (LinearMap.ker D).comap D := by
    rw [hk]
    exact bot_le
  have hq : (LinearMap.ker D).mapQ (LinearMap.ker D) D h =
      (2 : F) • (LinearMap.id : Module.End F (F ⧸ LinearMap.ker D)) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (LinearMap.ker D).mkQ_surjective x
    change (LinearMap.ker D).mkQ (D y) = (2 : F) • (LinearMap.ker D).mkQ y
    rw [← map_smul, hv, smul_eq_mul]
  change LinearMap.det ((LinearMap.ker D).mapQ (LinearMap.ker D) D h) = 2
  rw [hq, LinearMap.det_smul, LinearMap.det_id, hu, pow_one, mul_one]

theorem factor (hp : 2 < ringChar (LocalField.ResidueField F)) :
    twistedDiscriminantFactor F (LinearEquiv.neg F : F ≃ₗ[F] F) = 1 := by
  have h : valuation F (2 : F) = 1 := by
    simpa using CharZeroLocalField.valuation_natCast_eq_one F
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp)
  have ha : LocalField.residueNormalizedAbsoluteValue F (2 : F) = 1 :=
    LocalField.residueNormalizedAbsoluteValue_unit F (Units.mk0 2 (by norm_num))
      ((Valuation.mem_unitGroup_iff F (valuation F) _).mpr h)
  rw [twistedDiscriminantFactor, discriminant, ha, Real.sqrt_one]

end Langlands.Endoscopy.Weighted.Inversion
