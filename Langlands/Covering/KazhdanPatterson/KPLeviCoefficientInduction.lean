import Langlands.Covering.KazhdanPatterson.KPLeviPowerOrbit
import Langlands.Covering.KazhdanPatterson.KPUniformLeviComparison

/-! # Comparison by descending induction on the number of Levi blocks -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Filter
open BaseChange Global TraceFormula QuotientIntegration Covering.CentralCover KPLeviClass
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {c : ℤ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {B : BlockShape r}
local notation "Places" => Finset (KTheory.NumberFieldPlace K)

namespace KPTraceCoverData
variable {C : KPTraceCoverData hζ r c}
local notation "E" => C.datum.cocycle.Extension
local notation "P" => PowerIndex B n K

theorem LeviOrbitalWeight.onPowers (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    {W : E → ℂ} (hw : C.LeviOrbitalWeight B W) : OnPowers n (C.leviClassValue B W) := by
  intro t ht
  obtain ⟨y,rfl⟩ := mk_surjective B t
  rw [hw.classValue_mk B C y] at ht
  obtain ⟨x,hx⟩ := (C.goodLevi_iff_pow B hr h1 y).mp (hw.good B C y ht)
  exact ⟨x, congrArg (KPLeviClass.mk B) hx⟩

/-- If the covered weight isolates a power class, comparison of the class sums
and matching after summing over block translates detect its coefficient. -/
theorem CoefficientDescent.eq_of_matchedIsolation {a b I F : KPLeviClass B K → ℂ}
    {S : Set (KTheory.NumberFieldPlace K)} (D : C.CoefficientDescent B S a b)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi K} (hx : KPPrimaryLevi B x)
    (hs : Summable (fun t => a t * I t)) (hf : OnPowers n F)
    (hn : F (KPLeviClass.mk B (x ^ n)) ≠ 0)
    (hz : ∀ j : P, j.val ≠ KPLeviClass.mk B (x ^ n) → F j.val = 0)
    {k : ℕ} (hm : ∀ z : B.Levi K, KPPrimaryLevi B z → a (KPLeviClass.mk B z) ≠ 0 →
      (∑' u : Fin B.length → rootsOfUnity n K, I (KPLeviClass.mk B (translate B z u))) =
        (n : ℂ) ^ k * F (KPLeviClass.mk B (z ^ n)))
    (he : ∑' t, a t * I t = (n : ℂ) ^ k * ∑' t, b t * F t) :
    a (KPLeviClass.mk B x) = b (KPLeviClass.mk B (x ^ n)) := by
  let y := KPLeviClass.mk B (x ^ n)
  have hzero (t) (ht : t ≠ y) : F t = 0 := by
    by_contra h
    exact h (hz ⟨t,hf t h⟩ ht)
  have hsum (z : B.Levi K) (hp : KPPrimaryLevi B z) :
      (∑' t : power B n ⁻¹' {KPLeviClass.mk B (z ^ n)}, a t.val * I t.val) =
        (n : ℂ) ^ k * (a (KPLeviClass.mk B z) * F (KPLeviClass.mk B (z ^ n))) := by
    rw [hp.tsum_powerClass B hζ h1 (fun t => a t * I t)
      (fun _ h => (D.support (left_ne_zero_of_mul h)).primary B S)]
    change (∑' u : Fin B.length → rootsOfUnity n K,
        a (KPLeviClass.mk B (translate B z u)) * I (KPLeviClass.mk B (translate B z u))) = _
    simp only [D.linear_translate h1 hp, tsum_mul_left]
    by_cases h : a (KPLeviClass.mk B z) = 0
    · simp [h]
    rw [hm z hp h, mul_left_comm]
  have hother (t) (ht : t ≠ y) :
      (∑' i : power B n ⁻¹' {t}, a i.val * I i.val) = 0 := by
    by_cases h : ∃ i : power B n ⁻¹' {t}, a i.val * I i.val ≠ 0
    · obtain ⟨⟨u, hu⟩, hh⟩ := h
      obtain ⟨z, rfl⟩ := mk_surjective B u
      have hz' : KPLeviClass.mk B (z ^ n) = t := hu
      rw [← hz'] at ht ⊢
      rw [hsum z ((D.support (left_ne_zero_of_mul hh)).primary B S), hzero _ ht, mul_zero, mul_zero]
    · push Not at h
      exact (tsum_congr h).trans tsum_zero
  rw [← (hs.hasSum.tsum_fiberwise (power B n)).tsum_eq, tsum_eq_single y hother,
    tsum_eq_single y (fun t ht => by rw [hzero t ht, mul_zero]), hsum x hx] at he
  exact mul_right_cancel₀ hn (mul_left_cancel₀ (pow_ne_zero k
    (Nat.cast_ne_zero.mpr (NeZero.ne n))) he)

/-- Coefficients for all standard Levi subgroups with their descent formulas. -/
structure LeviCoefficientSystem (C : KPTraceCoverData hζ r c) where
  a : ∀ B : BlockShape r, Places → KPLeviClass B K → ℂ
  b : ∀ B : BlockShape r, Places → KPLeviClass B K → ℂ
  descent : ∀ B, ∀ᶠ S : Places in atTop, Nonempty (C.CoefficientDescent B S (a B S) (b B S))

namespace LeviCoefficientSystem
variable (D : C.LeviCoefficientSystem)

def Compatible (T : C.LeviSeries) : Prop := T.a = D.a T.B ∧ T.b = D.b T.B

/-- The geometric identity for a single test. The top orbital integrals are
specified up to nonzero normalization. The proper terms may depend on the test. -/
def GeometricIdentity (B : BlockShape r) (f : E → ℂ) (A : PowerIndex B n K → ℂ) : Prop :=
  ∃ (m : ℕ) (T : Fin m → C.LeviSeries),
    (∀ i, B.length < (T i).B.length ∧ D.Compatible (T i) ∧ (T i).Matches B.length) ∧
    ∀ᶠ S : Places in atTop, C.HasOutsideUnit S f →
      ∃ (w : Fin m → ℂ) (I : KPLeviClass B K → ℂ) (W : E → ℂ),
        C.LeviOrbitalWeight B W ∧ Summable (fun t => D.a B S t * I t) ∧
        (∀ j, C.leviClassValue B W j.val = 0 ↔ A j = 0) ∧
        (∀ x : B.Levi K, KPPrimaryLevi B x → D.a B S (KPLeviClass.mk B x) ≠ 0 →
          (∑' u : Fin B.length → rootsOfUnity n K, I (KPLeviClass.mk B (translate B x u))) =
            (n : ℂ) ^ B.length * C.leviClassValue B W (KPLeviClass.mk B (x ^ n))) ∧
        (∑' t, D.a B S t * I t) + ∑ i, w i * (T i).linear S =
          (n : ℂ) ^ B.length * ((∑' t, D.b B S t * C.leviClassValue B W t) +
            ∑ i, w i * (T i).covered S)

local notation "κ" => inl C.datum.cocycle
local notation "π" => kpCoverProjection C.datum
local notation "V" => C.adelicLeviPreimage B
local notation "Y" => fun j : P => C.leviRationalLift B ((PowerIndex.root j) ^ n)

variable (B) in
/-- Geometric identities for all smooth tests, with fixed nonzero quotient
measures and locally finite orbital pushforwards. -/
def OrbitalIdentities : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : MeasurableSpace V := borel V
  ∃ ν : ∀ j, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id V) ((Y) j))),
    (∀ j, ν j ≠ 0) ∧
    (∀ j, IsFiniteMeasureOnCompacts ((ν j).map
      (twistedOrbitFunction (MonoidHom.id V) ((Y) j) id))) ∧
    ∀ f, kpTraceAntiGenuine κ C.ε f → IsCoverTestFunction π f →
      D.GeometricIdentity B f (fun j => orbitalIntegral ((Y) j) (ν j) (f ∘ (V).subtype))

/-- Cancel all strictly finer terms with one common threshold for the chosen test. -/
theorem compare_step (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hg : D.OrbitalIdentities B)
    (ih : ∀ B' : BlockShape r, B.length < B'.length → EventualComparison B' n (D.a B') (D.b B')) :
    EventualComparison B n (D.a B) (D.b B) := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let : MeasurableSpace V := borel V
  obtain ⟨ν,hn,hf,hg'⟩ := hg
  intro x hx
  let j : P := ⟨KPLeviClass.mk B (x ^ n), x, rfl⟩
  obtain ⟨f,ha,ht,he⟩ := C.interpolate_leviPowerOrbitalIntegrals B hr h1
    (fun i : P => i.root) PowerIndex.injective ν hn hf (Finsupp.single j 1)
  obtain ⟨m,T,hT,hg⟩ := hg' f ha ht
  have hc (i : Fin m) : EventualComparison (T i).B n (T i).a (T i).b := by
    rw [(hT i).2.1.1, (hT i).2.1.2]
    exact ih _ (hT i).1
  have hp := eventually_all.mpr fun i => (T i).comparison hr h1 (hT i).2.2 (hc i)
  have := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r) (CommRingCat.of K)
  have : AlgebraicGeometry.Smooth (kpLinearScheme K r).X.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := Nat.card (Fin r × Fin r))
      (f := (kpLinearScheme K r).X.hom)
  have : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K r).X.hom := inferInstance
  obtain ⟨R,L,hR,hL,hL'⟩ := exists_common_test_bounds (f := fun _ : Unit => f) (fun _ => ht)
  filter_upwards [D.descent B, hp, hg, C.eventually_factor_outsideUnit R L hR hL]
    with S hD hs hG hu
  obtain ⟨D'⟩ := hD
  obtain ⟨w,I,W,hw,hi,hz,hm,h⟩ := hG (hu f ha (hL' ()))
  rw [mul_add, Finset.mul_sum] at h
  have hsum : ∑ i, w i * (T i).linear S = ∑ i, (n : ℂ) ^ B.length * (w i * (T i).covered S) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs i, mul_left_comm]
  rw [hsum] at h
  refine D'.eq_of_matchedIsolation h1 hx hi (hw.onPowers hr h1) ?_ ?_ hm (add_right_cancel h)
  · intro hzero
    have := (hz j).mp hzero
    rw [he j, Finsupp.single_eq_same] at this
    exact one_ne_zero this
  · intro i hi'
    apply (hz i).mpr
    rw [he i, Finsupp.single_eq_of_ne (show i ≠ j from fun e => hi' (congrArg Subtype.val e))]

/-- Descending induction from the diagonal Levi to the whole group. -/
theorem comparison (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hg : ∀ B, D.OrbitalIdentities B) (B : BlockShape r) :
    EventualComparison B n (D.a B) (D.b B) := by
  induction h : r - B.length using Nat.strong_induction_on generalizing B with
  | h k ih =>
    apply D.compare_step hr h1 (hg B)
    intro B' hlt
    have := B'.length_le
    exact ih (r - B'.length) (by omega) B' rfl

theorem compare_series (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hg : ∀ B, D.OrbitalIdentities B) {T : C.LeviSeries} (hc : D.Compatible T)
    {k : ℕ} (hm : T.Matches k) :
    ∀ᶠ S : Places in atTop, T.linear S = (n : ℂ) ^ k * T.covered S := by
  apply T.comparison hr h1 hm
  rw [hc.1, hc.2]
  exact D.comparison hr h1 hg T.B

end LeviCoefficientSystem
end KPTraceCoverData
end Langlands.KazhdanPatterson
