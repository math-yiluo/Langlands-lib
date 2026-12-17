import Langlands.Covering.KazhdanPatterson.KPGeometricCoefficientDetection

/-! # Detection of individual primary coefficients on compact sets -/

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
variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {c : ℤ} {B : BlockShape r}
local notation "V" => KTheory.NumberFieldPlace K

namespace KPLeviClass

/-- The set of rational power classes, including powers of nonprimary elements. -/
abbrev PowerIndex (B : BlockShape r) (n : ℕ) (K : Type) [Field K] :=
  {t : KPLeviClass B K // ∃ y : B.Levi K, mk B (y ^ n) = t}

def PowerIndex.root (j : PowerIndex B n K) : B.Levi K := j.property.choose

omit [NumberField K] in
theorem PowerIndex.power (j : PowerIndex B n K) : mk B (j.root ^ n) = j.val :=
  j.property.choose_spec

omit [NumberField K] in
theorem PowerIndex.injective : Function.Injective (fun j : PowerIndex B n K => mk B (j.root ^ n)) :=
  fun i j h => Subtype.ext (i.power.symm.trans (h.trans j.power))

/-- The threshold for comparison can depend on the rational element. -/
def EventualComparison (B : BlockShape r) (n : ℕ) (a b : Finset V → KPLeviClass B K → ℂ) : Prop :=
  ∀ x : B.Levi K, KPPrimaryLevi B x → ∀ᶠ S in atTop,
    a S (mk B x) = b S (mk B (x ^ n))

variable {a b : Finset (KTheory.NumberFieldPlace K) → KPLeviClass B K → ℂ}

omit [NumberField K] in
theorem EventualComparison.on_finite (h : EventualComparison B n a b)
    {A : Set (KPLeviClass B K)} (hA : A.Finite) :
    ∀ᶠ S : Finset V in atTop, ∀ x : B.Levi K, KPPrimaryLevi B x → mk B x ∈ A →
      a S (mk B x) = b S (mk B (x ^ n)) := by
  have h' (t) : ∀ᶠ S : Finset V in atTop, ∀ x : B.Levi K, KPPrimaryLevi B x → mk B x = t →
      a S t = b S (power B n t) := by
    by_cases he : ∃ x, KPPrimaryLevi B x ∧ mk B x = t
    · obtain ⟨x,hx,rfl⟩ := he
      filter_upwards [h x hx] with S hs _ _ _ using hs
    · exact Eventually.of_forall fun _ x hx he' => (he ⟨x,hx,he'⟩).elim
  filter_upwards [(eventually_all_finite hA).mpr (fun t _ => h' t)] with S hs x hx ht
  exact hs _ ht x hx rfl

theorem EventualComparison.on_compact [NeZero n] (h : EventualComparison B n a b)
    {Ω : Set (AdelicGL K r)} (hΩ : IsCompact Ω) :
    ∀ᶠ S : Finset V in atTop, ∀ x : B.Levi K, KPPrimaryLevi B x → mk B (x ^ n) ∈ ambientSupport B Ω →
      a S (mk B x) = b S (mk B (x ^ n)) :=
  h.on_finite (finite_preimage_power B n (finite_ambientSupport B hΩ))

end KPLeviClass

namespace KPTraceCoverData
variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ r c}
local notation "P" => PowerIndex B n K

/-- Isolating a rational power measures its entire primary fibre with the
factor given by the number of independent block translates. -/
theorem CoefficientDescent.eq_of_powerIsolation {a b F : KPLeviClass B K → ℂ} {S : Set V}
    (D : C.CoefficientDescent B S a b) (h1 : KPMezoAssumptionOne n r c)
    {x : B.Levi K} (hx : KPPrimaryLevi B x) (hf : OnPowers n F)
    (hn : F (KPLeviClass.mk B (x ^ n)) ≠ 0)
    (hz : ∀ j : P, j.val ≠ KPLeviClass.mk B (x ^ n) → F j.val = 0)
    (he : ∑' t, a t * F (power B n t) = (n : ℂ) ^ B.length * ∑' t, b t * F t) :
    a (KPLeviClass.mk B x) = b (KPLeviClass.mk B (x ^ n)) := by
  let y := KPLeviClass.mk B (x ^ n)
  have hzero (t) (ht : t ≠ y) : F t = 0 := by
    by_contra h
    exact h (hz ⟨t,hf t h⟩ ht)
  have hs : Summable (fun t => a t * F (power B n t)) := by
    apply summable_of_hasFiniteSupport
    apply (finite_power_fiber B n y).subset
    intro t ht
    exact show power B n t = y from by_contradiction fun h => right_ne_zero_of_mul ht (hzero _ h)
  have hsum := (hs.hasSum.tsum_fiberwise (power B n)).tsum_eq.symm
  rw [hsum, tsum_eq_single y, tsum_eq_single y] at he
  · dsimp only [y] at he
    rw [hx.tsum_powerClass B hζ h1 (fun t => a t * F (power B n t))
      (fun _ h => (D.support (left_ne_zero_of_mul h)).primary B S)] at he
    change (∑' u : Fin B.length → rootsOfUnity n K,
      a (KPLeviClass.mk B (translate B x u)) * F (KPLeviClass.mk B (translate B x u ^ n))) = _ at he
    have hcard : Nat.card (rootsOfUnity n K) = n :=
      (isPrimitiveRoot_of_mem_primitiveRoots hζ.choose_spec).card_rootsOfUnity
    simp only [D.linear_translate h1 hx, translate_pow, tsum_const, nsmul_eq_mul,
      Nat.card_fun, Nat.card_fin, hcard, Nat.cast_pow] at he
    exact mul_right_cancel₀ hn (mul_left_cancel₀ (pow_ne_zero B.length
      (Nat.cast_ne_zero.mpr (NeZero.ne n))) he)
  · intro t ht
    rw [hzero t ht, mul_zero]
  · intro t ht
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    intro i
    rw [show power B n i.val = t from i.property, hzero t ht, mul_zero]

variable (C) (B)
local notation "E" => C.datum.cocycle.Extension
local notation "κ" => inl C.datum.cocycle
local notation "π" => kpCoverProjection C.datum
local notation "Y" => fun i : P => C.rationalLift (B.leviEmbedding K ((PowerIndex.root i) ^ n))

/-- One-block coefficient comparison from orbital testing on all rational powers.
The threshold for the sum identity may depend on the test, and the normalization
of a nonzero orbital integral may depend on both the test and the set of places. -/
theorem eventualComparison_of_orbitalEquality (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hB : B.length = 1) (a b : Finset V → KPLeviClass B K → ℂ)
    (hd : ∀ᶠ S : Finset V in atTop, Nonempty (C.CoefficientDescent B S (a S) (b S))) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace E := borel E
    ∀ (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id E) ((Y) i)))),
      (∀ i, ν i ≠ 0) →
      (∀ i, IsFiniteMeasureOnCompacts ((ν i).map
        (twistedOrbitFunction (MonoidHom.id E) ((Y) i) id))) →
      (∀ f, kpTraceAntiGenuine κ C.ε f → IsCoverTestFunction π f →
        ∀ᶠ S : Finset V in atTop, C.HasOutsideUnit S f →
          ∃ F : KPLeviClass B K → ℂ, OnPowers n F ∧
            (∀ i : P, F i.val = 0 ↔ orbitalIntegral ((Y) i) (ν i) f = 0) ∧
            (∑' t, a S t * F (power B n t)) = n * ∑' t, b S t * F t) →
      EventualComparison B n a b := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let : MeasurableSpace E := borel E
  intro ν hn hf hg x hx
  let j : P := ⟨KPLeviClass.mk B (x ^ n), x, rfl⟩
  obtain ⟨f,ha,ht,he⟩ := C.interpolate_powerOrbitalIntegrals B hr h1 hB
    (fun i : P => i.root) PowerIndex.injective ν hn hf (Finsupp.single j 1)
  have := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r) (CommRingCat.of K)
  have : AlgebraicGeometry.Smooth (kpLinearScheme K r).X.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := Nat.card (Fin r × Fin r))
      (f := (kpLinearScheme K r).X.hom)
  have : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K r).X.hom := inferInstance
  obtain ⟨R,L,hR,hL,hL'⟩ := exists_common_test_bounds (f := fun _ : Unit => f) (fun _ => ht)
  filter_upwards [hd, hg f ha ht, C.eventually_factor_outsideUnit R L hR hL] with S hD hs hu
  obtain ⟨D⟩ := hD
  obtain ⟨F,hF,hz,h⟩ := hs (hu f ha (hL' ()))
  refine D.eq_of_powerIsolation h1 hx hF ?_ ?_ (by rw [hB, pow_one]; exact h)
  · intro hzero
    have := (hz j).mp hzero
    rw [he j, Finsupp.single_eq_same] at this
    exact one_ne_zero this
  · intro i hi
    apply (hz i).mpr
    rw [he i, Finsupp.single_eq_of_ne (show i ≠ j from fun e => hi (congrArg Subtype.val e))]

end KPTraceCoverData
end Langlands.KazhdanPatterson
