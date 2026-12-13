import Langlands.Covering.KazhdanPatterson.KPScalarRelativeUnit
import Langlands.BaseChange.NonarchimedeanParabolicOrbitalDescent
import Langlands.BaseChange.NormalizedParabolicConstantTermUnit
import Langlands.BaseChange.LeviClassSystem

/-! # Relative unit comparison for translation by a block scalar -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open BaseChange HarmonicAnalysis JacquetLanglands TraceFormula QuotientIntegration
open MeasureTheory MeasureTheory.Measure LocalField
open scoped Classical

attribute [local instance] glMeasurableSpace glBorelSpace leftQuotient_borelSpace
  LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_secondCountableTopology
attribute [local instance high] leftQuotientMeasurableSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ} (B : BlockShape r)

local notation "G" => GeneralLinear r F
local notation "M" => B.Levi F
local notation "K" => standardMaximalCompact F r
local notation "J" => (leviIntegralCompacts F B : Set M)
local notation "ι" => B.leviEmbedding F
local notation "Δ" => kpWeylDiscriminantFactor

private def unitTest (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r : ℕ) : SchwartzBruhat (GeneralLinear r F) := by
  have hK := isCompact_standardMaximalCompact F r
  have hcl : IsClopen (standardMaximalCompact F r : Set (GeneralLinear r F)) :=
    ⟨hK.isClosed, isOpen_standardMaximalCompact F r⟩
  exact ⟨Set.indicator _ 1, (LocallyConstant.indicator
    (LocallyConstant.const _ (1 : ℂ)) hcl).isLocallyConstant,
    HasCompactSupport.intro' hK hcl.isClosed (fun _ hx => Set.indicator_of_notMem hx _)⟩

private theorem orbital_out {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    (x : N) (S : Set N) (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N) x))) :
    orbitalIntegral x ν (S.indicator 1) =
      ∫ q, (if q.out⁻¹ * x * q.out ∈ S then (1 : ℂ) else 0) ∂ν := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  conv_lhs => arg 4; rw [← Quotient.out_eq q]
  rw [twistedOrbitFunction_mk]
  rfl

set_option maxHeartbeats 900000 in
private theorem normalized_descent (d : M) (hd : IsRegularSemisimple (ι d))
    (A : Subgroup M) (H : Subgroup G)
    (hA : A = twistedCentralizer (MonoidHom.id M) d) (hH : H = glCentralizer (ι d))
    (μ : Measure G) [μ.IsHaarMeasure] (hμ : μ K = 1)
    (α : Measure A) [α.IsHaarMeasure] [α.IsMulRightInvariant]
    (β : Measure H) [β.IsHaarMeasure] [β.IsMulRightInvariant]
    (η : Measure (LeftQuotient A)) (ν : Measure (LeftQuotient H))
    (hη : IsCompatible A (orbitalDescentLeviHaar F B) α η) (hν : IsCompatible H μ β ν)
    (hmap : α.map (fun x : A => ι x.val) = β.map (fun x : H => x.val)) :
    (Δ (ι d) : ℂ) * (∫ q, (if q.out⁻¹ * ι d * q.out ∈ K then (1 : ℂ) else 0) ∂ν) =
      (Real.sqrt (residueNormalizedAbsoluteValue F (∏ i, weylDiscriminant (d i))) : ℂ) *
        (∫ q, (if q.out⁻¹ * d * q.out ∈ J then (1 : ℂ) else 0) ∂η) := by
  subst A H
  have h := nonarchimedeanParabolicOrbitalDescent B μ hμ d hd α β η ν hη hν hmap (unitTest F r)
  have he : ⇑(unitTest F r) = (K : Set G).indicator 1 := rfl
  rw [normalizedParabolicConstantTerm_unit F B _ he, he, orbital_out, orbital_out] at h
  rw [kpWeylDiscriminantFactor, weylDiscriminant_leviEmbedding B d (isRegularSemisimple_block B hd),
    map_mul, Real.sqrt_mul (apply_nonneg _ _), Complex.ofReal_mul, mul_assoc]
  exact congrArg (_ * ·) h

private theorem levi_unit_translate (z : Fin B.length → Fˣ) (hz : ∀ i : Fin B.length,
    scalar (z i) ∈ standardMaximalCompact F (B.size i)) (d y : M) :
    y⁻¹ * ((fun i => scalar (z i) : M) * d) * y ∈ J ↔ y⁻¹ * d * y ∈ J := by
  rw [coe_leviIntegralCompacts]
  simp only [Set.mem_ofPred_eq, Pi.mul_apply, Pi.inv_apply]
  apply forall_congr'
  intro i
  rw [← mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute (z i) (y i)⁻¹,
    mul_assoc (scalar (z i)), mul_assoc (scalar (z i)),
    (standardMaximalCompact F (B.size i)).mul_mem_cancel_left (hz i)]

/-- Multiplication by an integral scalar in each Levi block preserves the normalized unit
orbital integral for regular elements on a common centralizer quotient. -/
def KPLeviScalarRelativeUnit (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ} (B : BlockShape r) : Prop :=
  ∀ (z : Fin B.length → Fˣ) (d : B.Levi F),
    (∀ i, scalar (z i) ∈ standardMaximalCompact F (B.size i)) →
    IsRegularSemisimple (B.leviEmbedding F d) →
    IsRegularSemisimple (B.leviEmbedding F ((fun i => scalar (z i)) * d)) →
    RelativeUnitComparison (standardMaximalCompact F r)
      (B.leviEmbedding F ((fun i => scalar (z i)) * d)) (B.leviEmbedding F d) 1
      (Δ (B.leviEmbedding F d)) (Δ (B.leviEmbedding F ((fun i => scalar (z i)) * d)))

set_option maxHeartbeats 1500000 in
/-- Apply parabolic descent twice with the same centralizer measures. -/
theorem kpLeviScalarRelativeUnit : KPLeviScalarRelativeUnit F B := by
  intro z d hz hd hd' C hC' hC _ ν hν hright
  rw [← glCentralizer_eq_centralizer] at hC hC'
  subst hC
  let s : M := fun i => scalar (z i)
  let H := glCentralizer (ι d)
  let A := twistedCentralizer (MonoidHom.id M) d
  have hA' : A = twistedCentralizer (MonoidHom.id M) (s * d) := by
    change twistedCentralizer _ _ = _
    rw [twistedCentralizer_id, twistedCentralizer_id]
    ext x
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
    have hc : x * s = s * x := funext fun i => (Matrix.GeneralLinearGroup.scalar_commute (z i) (x i)).symm
    rw [← mul_assoc x, hc, mul_assoc, mul_assoc, mul_right_inj]
  have hH : IsClosed (H : Set G) := isClosed_twistedCentralizer (MonoidHom.id G) continuous_id _
  have hA : IsClosed (A : Set M) := isClosed_twistedCentralizer (MonoidHom.id M) continuous_id _
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : LocallyCompactSpace A := hA.locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  let : SecondCountableTopology A := TopologicalSpace.Subtype.secondCountableTopology (A : Set M)
  let K₀ : TopologicalSpace.PositiveCompacts G := {
    carrier := K
    isCompact' := isCompact_standardMaximalCompact F r
    interior_nonempty' := by rw [(isOpen_standardMaximalCompact F r).interior_eq]; exact ⟨1, (K).one_mem⟩ }
  let μ : Measure G := Measure.haarMeasure K₀
  let : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant F r μ
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let β : Measure H := Measure.haar
  let : β.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure β
  let : β.IsMulRightInvariant := ⟨fun x => by
    have he : (· * x) = (x * ·) := funext fun y => glCentralizer_mul_comm hd y x
    rw [he, map_mul_left_eq_self]⟩
  let e := leviCentralizerEquiv B d (glCentralizer_le_leviSubgroup_of_isRegularSemisimple B d hd)
  let α : Measure A := β.map e.symm
  let : α.IsHaarMeasure := e.symm.isHaarMeasure_map β
  let : α.IsMulRightInvariant := isMulRightInvariant_map e.symm β
  let : α.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure α
  have hmap : α.map (fun x : A => ι x.val) = β.map (fun x : H => x.val) := by
    have he : (fun x : A => ι x.val) = (fun x : H => x.val) ∘ e := by
      funext x; exact (leviCentralizerEquiv_apply_val B d _ x).symm
    have hm : Measurable (⇑e) := e.continuous.measurable
    have hm' : Measurable (⇑e.symm) := e.symm.continuous.measurable
    have hv : Measurable (fun x : H => x.val) := continuous_subtype_val.measurable
    rw [he, ← Measure.map_map hv hm]
    dsimp only [α]
    rw [Measure.map_map hm hm']
    simp
  let : (orbitalDescentLeviHaar F B).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨η, hη⟩ := compatibleMeasureExists A hA (orbitalDescentLeviHaar F B) α
  obtain ⟨ν₀, hν₀⟩ := compatibleMeasureExists H hH μ β
  have hμ : μ K = 1 := Measure.haarMeasure_self (K₀ := K₀)
  have h₀ := normalized_descent B d hd A H rfl rfl μ hμ α β η ν₀ hη hν₀ hmap
  have h₁ := normalized_descent B (s * d) hd' A H hA' hC' μ hμ α β η ν₀ hη hν₀ hmap
  have hD (i : Fin B.length) : weylDiscriminant ((s * d) i) = weylDiscriminant (d i) :=
    weylDiscriminant_scalar_mul (z i) (d i)
  have htest (y : M) : y⁻¹ * (s * d) * y ∈ J ↔ y⁻¹ * d * y ∈ J := levi_unit_translate B z hz d y
  simp only [hD, htest] at h₁
  have heq := h₀.trans h₁.symm
  by_cases hzero : ν = 0
  · simp [hzero]
  let : ν.Regular := hν
  let : ν₀.Regular := hν₀.regular
  obtain ⟨a, ha, rfl⟩ := exists_pos_smul_eq_of_rightInvariant_quotient H hH β ν ν₀
    hzero hν₀.nonzero hright hν₀.right_invariant
  simp only [MonoidHom.one_apply, Units.val_one, one_mul, integral_smul_measure,
    ENNReal.toReal_ofReal ha.le, Complex.real_smul]
  simpa only [mul_left_comm _ (a : ℂ)] using congrArg ((a : ℂ) * ·) heq

end Langlands.KazhdanPatterson
