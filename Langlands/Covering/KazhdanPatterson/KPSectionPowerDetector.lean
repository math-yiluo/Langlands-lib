import Langlands.Covering.KazhdanPatterson.KPTraceGoodCriterion
import Langlands.Covering.KazhdanPatterson.KPStarSectionLocalSupport
import Langlands.Covering.KazhdanPatterson.DeterminantPadding

/-! # Detecting rational powers by auxiliary determinant conditions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Global Global.Arithmetic.IdeleSUnits NumberField IsDedekindDomain KTheory Filter
open GeneralLinear (determinant scalar)
open JacquetLanglands BaseChange

variable {K : Type} [Field K] [NumberField K] {n r : ℕ}
local notation "V" => HeightOneSpectrum (𝓞 K)
local notation "E" v:arg => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)

/-- Local power tests on `T` detect global powers among elements with valuation
divisible by `n` away from `S`. -/
def IsKPSectionPowerDetector (n : ℕ) (S T : Finset V) : Prop :=
  ∀ a ∈ powerSelmer K n S,
    (∀ v ∈ T, ∃ b : (E v)ˣ, b ^ n = Units.map (algebraMap K (E v)).toMonoidHom a) →
    ∃ y : Kˣ, y ^ n = a

/-- The detecting places can be chosen in any cofinite set. -/
theorem exists_kpSectionPowerDetector [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
    (S : Finset V) {p : V → Prop} (hp : ∀ᶠ v in cofinite, p v) :
    ∃ T : Finset V, (∀ v ∈ T, p v) ∧ IsKPSectionPowerDetector n S T := by
  classical
  let P := (powMonoidHom (α := Kˣ) n).range
  let π := QuotientGroup.mk' P
  let A := (powerSelmer K n S).map π
  have : Finite A := finite_map_powerSelmer (K := K) (NeZero.ne n) S
  let B := {q : A // q.val ≠ 1}
  let := Fintype.ofFinite B
  have hw (q : B) : ∃ v : V, p v ∧ ¬ ∃ b : (E v)ˣ,
      b ^ n = Units.map (algebraMap K (E v)).toMonoidHom q.val.val.out := by
    by_contra h
    push Not at h
    have hy : ∃ y : Kˣ, y ^ n = q.val.val.out := by
      apply Global.Arithmetic.LocalGlobalUnitPowers.exists_pow_eq_of_eventually_pow (NeZero.ne n) hζ
      filter_upwards [hp] with v hv
      obtain ⟨b, hb⟩ := h v hv
      refine ⟨finitePlaceCompletionRingEquiv v b.val, ?_⟩
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hb, Units.coe_map]
      change finitePlaceCompletionRingEquiv v (algebraMap K (E v) (q.val.val.out : K)) = _
      rw [finitePlaceCompletionRingEquiv_toCompletion, NumberField.FinitePlace.embedding_apply]
      rfl
    apply q.property
    have hmem : q.val.val.out ∈ P := hy
    exact (Quotient.out_eq q.val.val).symm.trans ((QuotientGroup.eq_one_iff _).mpr hmem)
  choose w hw hbad using hw
  refine ⟨Finset.univ.image w, ?_, ?_⟩
  · intro v hv
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
    exact hw q
  intro a ha hloc
  change a ∈ P
  apply (QuotientGroup.eq_one_iff a).mp
  by_contra hne
  let q : B := ⟨⟨π a, a, ha, rfl⟩, hne⟩
  have hd : q.val.val.out / a ∈ P := QuotientGroup.eq_iff_div_mem.mp (Quotient.out_eq q.val.val)
  obtain ⟨d, hd⟩ := hd
  have he : q.val.val.out = d ^ n * a := (div_eq_iff_eq_mul.mp hd.symm)
  obtain ⟨b, hb⟩ := hloc (w q) (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)
  apply hbad q
  refine ⟨Units.map (algebraMap K (E (w q))).toMonoidHom d * b, ?_⟩
  rw [mul_pow, hb, he, map_mul, map_pow]

variable {S T : Finset (HeightOneSpectrum (𝓞 K))}

/-- A rational matrix integral up to conjugacy away from `S` has globally
power determinant if its determinant is a power at the detecting places. -/
theorem IsKPSectionPowerDetector.determinant_pow (h : IsKPSectionPowerDetector n S T)
    (x : GeneralLinear r K)
    (hi : ∀ v ∉ S, ∃ g : GeneralLinear r (E v),
      g⁻¹ * baseChange K (E v) r x * g ∈ GeneralLinearGroup.integralSubgroup (Fin r)
        (kpNumberFieldIntegralRings (.inl v)))
    (hp : ∀ v ∈ T, ∃ b : (E v)ˣ, b ^ n = determinant (baseChange K (E v) r x)) :
    ∃ y : Kˣ, y ^ n = determinant x := by
  have he (v : V) : determinant (baseChange K (E v) r x) =
      Units.map (algebraMap K (E v)).toMonoidHom (determinant x) := by
    simp only [baseChange, determinant, Matrix.GeneralLinearGroup.map_det]
    rfl
  apply h (determinant x) _ (fun v hv => by rw [← he]; exact hp v hv)
  apply mem_powerSelmer_iff.mpr
  intro v hv
  obtain ⟨g, hg⟩ := hi v hv
  have hu : determinant (baseChange K (E v) r x) ∈
      (kpNumberFieldIntegralRings (.inl v)).toSubmonoid.units := by
    have heq : determinant (g⁻¹ * baseChange K (E v) r x * g) =
        determinant (baseChange K (E v) r x) := by
      rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
    rw [← heq]
    exact determinant_mem_unitSubgroup _ hg
  exact exists_pow_eq_unitExponent_of_local v (determinant x) 1
    (determinant (baseChange K (E v) r x)) hu.1 hu.2 (by rw [one_pow, one_mul]; exact (he v).symm)

omit [NumberField K] in
/-- When the determinant is a power the rational normalization in the good
class criterion can be undone by an actual scalar power. -/
theorem kpSection_power_of_normalize (c : ℤ) (x : GeneralLinear r K)
    (hd : ∃ y : Kˣ, y ^ n = determinant x)
    (hx : ∃ g : GeneralLinear r K, g ^ n = kpTraceRationalNormalize c x) :
    ∃ g : GeneralLinear r K, g ^ n = x := by
  obtain ⟨y, hy⟩ := hd
  obtain ⟨g, hg⟩ := hx
  let a := y ^ (2 * c + 1)
  have ha : a ^ n = traceDeterminantScalar c x := by
    rw [traceDeterminantScalar, ← hy, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, zpow_mul']
  refine ⟨scalar a * g, ?_⟩
  rw [(show Commute (scalar a) g from Matrix.GeneralLinearGroup.scalar_commute _ _).mul_pow,
    ← map_pow, ha, hg, kpTraceRationalNormalize, map_inv, mul_inv_cancel_left]

end Langlands.KazhdanPatterson
