import Langlands.Covering.KazhdanPatterson.KPSeparatedCentralizer
import Langlands.Covering.KazhdanPatterson.KPFiniteIntegralTransport
import Langlands.Group.GL.IntegralConjugatePower

/-! # The support factor in semisimple descent of Levi coefficients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open _root_.Algebra
open Matrix.GeneralLinearGroup (map)
open GeneralLinearGroup (integralSubgroup exists_conj_mem_integralSubgroup_of_pow)
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open private kpNumberFieldIntegralRings_eq_integer from Langlands.Covering.KazhdanPatterson.KPFiniteIntegralTransport
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {r n : ℕ} (B : BlockShape r) {F : Type} [Field F]

section Perfect
variable [PerfectField F]

/-- The nilpotent difference between a polynomial in a matrix and its
semisimple part preserves the unit or nilpotent alternative. -/
theorem kpPrimary_semisimple_iff (x : GeneralLinear r F) : KPPrimary (kpSemisimplePart x) ↔
    KPPrimary x := by
  refine ⟨fun hx a ha => ?_, fun h => h.semisimple⟩
  rw [adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨p, rfl⟩ := ha
  let y := Polynomial.aeval x.val p
  let s := matrixSemisimplePart y
  have hs : s ∈ F[(kpSemisimplePart x).val] := by
    rw [adjoin_singleton_eq_range_aeval]
    exact ⟨p, (matrixSemisimplePart_aeval x.val p).symm⟩
  have hn : IsNilpotent (y - s) := isNilpotent_sub_matrixSemisimplePart y
  have hc : Commute y s := commute_of_mem_adjoin_self (matrixSemisimplePart_mem_adjoin y)
  have hcs := hc.sub_left (Commute.refl s)
  change IsUnit y ∨ IsNilpotent y
  rcases hx s hs with hu | hnil
  · left
    simpa only [sub_add_cancel] using hn.isUnit_add_right_of_commute hu hcs
  · right
    simpa only [sub_add_cancel] using hcs.isNilpotent_add hn hnil

theorem kpSemisimplePart_conj (x g : GeneralLinear r F) :
    kpSemisimplePart (g * x * g⁻¹) = g * kpSemisimplePart x * g⁻¹ := by
  apply (mul_left_inj g).mp
  rw [mul_assoc _ g⁻¹ g, inv_mul_cancel, mul_one]
  apply Units.ext
  exact kpSemisimplePart_intertwines _ _ g.val (congrArg Units.val
    (show g * x * g⁻¹ * g = g * x by group))

theorem kpLeviSemisimple_pow (x : B.Levi F) (n : ℕ) :
    kpLeviSemisimple B (x ^ n) = kpLeviSemisimple B x ^ n :=
  funext fun i => kpSemisimplePart_pow (x i) n

end Perfect

/-- The local orbit meets the integral group. -/
def kpIntegralConjugate (O : Subring F) (x : GeneralLinear r F) : Prop :=
  ∃ y ∈ integralSubgroup (Fin r) O, IsConj x y

theorem kpIntegralConjugate_pow_iff (O : Subring F) [IsPrincipalIdealRing O]
    [IsFractionRing O F] (x : GeneralLinear r F) (hn : 0 < n) :
    kpIntegralConjugate O (x ^ n) ↔ kpIntegralConjugate O x := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨g, rfl⟩ := isConj_iff.mp h
    obtain ⟨z, hz⟩ := exists_conj_mem_integralSubgroup_of_pow O (g * x * g⁻¹) hn
      (by rwa [conj_pow])
    exact ⟨_, hz, isConj_iff.mpr ⟨z⁻¹ * g, by group⟩⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨g, rfl⟩ := isConj_iff.mp h
    exact ⟨_, Subgroup.pow_mem _ hy n, isConj_iff.mpr ⟨g, conj_pow.symm⟩⟩

namespace KPLeviClass
variable {K : Type} [Field K] [NumberField K] (S : Set (KTheory.NumberFieldPlace K))
local notation "Fv" v => placeCompletion K (Sum.inl v)

/-- Block primarity and integral conjugates of the semisimple part at all
finite places outside the specified set. -/
def CoefficientSupport (x : B.Levi K) : Prop :=
  KPPrimaryLevi B (kpLeviSemisimple B x) ∧
  ∀ v : HeightOneSpectrum (𝓞 K), Sum.inl v ∉ S → ∀ i : Fin B.length,
    kpIntegralConjugate (kpNumberFieldIntegralRings (K := K) (.inl v))
      (map (algebraMap K (Fv v)) (kpLeviSemisimple B x i))

theorem CoefficientSupport.primary {x : B.Levi K} (hx : CoefficientSupport B S x) :
    KPPrimaryLevi B x := fun i => (kpPrimary_semisimple_iff (x i)).mp (hx.1 i)

theorem CoefficientSupport.congr {x y : B.Levi K} (hx : CoefficientSupport B S x)
    (he : mk B x = mk B y) : CoefficientSupport B S y := by
  have h (i : Fin B.length) : IsConj (kpLeviSemisimple B x i) (kpLeviSemisimple B y i) := by
    obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (congrFun he i))
    exact isConj_iff.mpr ⟨g, by simp only [kpLeviSemisimple, ← hg, kpSemisimplePart_conj]⟩
  constructor
  · intro i
    obtain ⟨g, hg⟩ := isConj_iff.mp (h i)
    rw [← hg]
    exact (hx.1 i).conj g
  · intro v hv i
    obtain ⟨z, hz, hc⟩ := hx.2 v hv i
    exact ⟨z, hz, ((map (algebraMap K (Fv v))).map_isConj (h i).symm).trans hc⟩

/-- On the ordinary primary locus the support factor agrees with the one
for the power. The reverse implication concerns this locus only. -/
theorem coefficientSupport_pow_iff (hn : 0 < n) {x : B.Levi K} (hx : KPPrimaryLevi B x) :
    CoefficientSupport B S (x ^ n) ↔ CoefficientSupport B S x := by
  unfold CoefficientSupport
  rw [kpLeviSemisimple_pow]
  refine and_congr ⟨fun _ i => (hx i).semisimple, fun _ i => (hx i).semisimple.pow n⟩ ?_
  refine forall_congr' fun v => forall_congr' fun _ => forall_congr' fun i => ?_
  rw [Pi.pow_apply, map_pow, kpNumberFieldIntegralRings_eq_integer v]
  exact kpIntegralConjugate_pow_iff (FML.ringOfIntegers (HeightOneSpectrum.adicAbv K v).Completion)
    _ hn

end KPLeviClass
end Langlands.KazhdanPatterson
