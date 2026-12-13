import Langlands.Covering.KazhdanPatterson.KPTraceGoodCriterion
import Langlands.Covering.KazhdanPatterson.KPTraceEllipticPower

/-! # Parameters for rational good regular elliptic classes -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar scalarToCenter determinant)
open Langlands.Global JacquetLanglands BaseChange KTheory
open scoped Classical
attribute [local instance] trivialCoefficientAction

section Classes

variable {K : Type*} [Field K] {r n : ℕ} {c : ℤ}

/-- The cosets modulo powers having a scalar satisfying the center condition. -/
def kpTraceScalarClasses (K : Type*) [Field K] (n r : ℕ) (c : ℤ) :=
  {q : Kˣ ⧸ (powMonoidHom (α := Kˣ) n).range //
    ∃ a : Kˣ, a ∈ kpTraceCentralScalars Kˣ n r c ∧ QuotientGroup.mk a = q}

/-- One scalar satisfying the center condition in each such coset. -/
def kpTraceScalarClasses.rep (q : kpTraceScalarClasses K n r c) : Kˣ := q.property.choose

theorem kpTraceScalarClasses.rep_mem (q : kpTraceScalarClasses K n r c) :
    q.rep ∈ kpTraceCentralScalars Kˣ n r c := q.property.choose_spec.1

theorem kpTraceScalarClasses.mk_rep (q : kpTraceScalarClasses K n r c) :
    QuotientGroup.mk q.rep = q.val := q.property.choose_spec.2

/-- Ordinary conjugacy classes represented by regular elliptic powers. -/
def kpTracePowerClasses (K : Type*) [Field K] (n r : ℕ) :=
  {C : ConjClasses (GeneralLinear r K) // ∃ x : GeneralLinear r K,
    IsRegularElliptic (x ^ n) ∧ ConjClasses.mk (x ^ n) = C}

/-- Translate a class by a scalar matrix. -/
def kpTraceClassTranslate (a : Kˣ) : ConjClasses (GeneralLinear r K) → ConjClasses (GeneralLinear r K) :=
  Quotient.lift (fun x => ConjClasses.mk (scalar a * x)) (by
    intro x y h
    obtain ⟨u, hu⟩ := isConj_iff.mp (show IsConj x y from h)
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    refine isConj_iff.mpr ⟨u, ?_⟩
    have hc : Commute (scalar a) u := Matrix.GeneralLinearGroup.scalar_commute _ _
    rw [← mul_assoc, hc.symm.eq, mul_assoc (scalar a) u x, mul_assoc (scalar a), hu])

theorem kpTraceClassTranslate_mk (a : Kˣ) (x : GeneralLinear r K) :
    kpTraceClassTranslate a (ConjClasses.mk x) = ConjClasses.mk (scalar a * x) := rfl

theorem kpTraceClassTranslate_injective (a : Kˣ) :
    Function.Injective (kpTraceClassTranslate (r := r) a) := by
  apply Function.LeftInverse.injective (g := kpTraceClassTranslate a⁻¹)
  intro C
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep C
  rw [kpTraceClassTranslate_mk, kpTraceClassTranslate_mk, map_inv, inv_mul_cancel_left]

/-- The class of a central multiple of a power determines its scalar coset. -/
theorem traceDeterminantScalar_mk {a : Kˣ} (ha : a ∈ kpTraceCentralScalars Kˣ n r c)
    (x : GeneralLinear r K) :
    (QuotientGroup.mk (traceDeterminantScalar c (scalar a * x ^ n)) :
      Kˣ ⧸ (powMonoidHom (α := Kˣ) n).range) = QuotientGroup.mk a := by
  obtain ⟨b, hb⟩ := mem_kpTraceCentralScalars.mp ha
  rw [traceDeterminantScalar_of_scalar_mul_pow c hb, QuotientGroup.eq_iff_div_mem,
    mul_div_cancel_left]
  exact ⟨_, rfl⟩

/-- Class obtained from a scalar coset and an elliptic power class, using the
chosen scalar representative. -/
def kpTraceClassOfParameter (p : kpTraceScalarClasses K n r c × kpTracePowerClasses K n r) :
    ConjClasses (GeneralLinear r K) := kpTraceClassTranslate p.1.rep p.2.val

theorem kpTraceClassOfParameter_injective :
    Function.Injective (kpTraceClassOfParameter (K := K) (n := n) (r := r) (c := c)) := by
  rintro ⟨a, X⟩ ⟨b, Y⟩ h
  change kpTraceClassTranslate a.rep X.val = kpTraceClassTranslate b.rep Y.val at h
  have he : a = b := by
    obtain ⟨x, _, hx⟩ := X.property
    obtain ⟨y, _, hy⟩ := Y.property
    rw [← hx, ← hy, kpTraceClassTranslate_mk, kpTraceClassTranslate_mk,
      ConjClasses.mk_eq_mk_iff_isConj] at h
    have hd := isConj_iff_eq.mp (determinant.map_isConj h)
    apply Subtype.ext
    rw [← a.mk_rep, ← b.mk_rep, ← traceDeterminantScalar_mk a.rep_mem x,
      ← traceDeterminantScalar_mk b.rep_mem y, traceDeterminantScalar, traceDeterminantScalar, hd]
  subst b
  exact Prod.ext rfl (Subtype.ext (kpTraceClassTranslate_injective a.rep h))

theorem exists_kpTraceClassOfParameter [CharZero K] {a : Kˣ} (ha : a ∈ kpTraceCentralScalars Kˣ n r c)
    (x : GeneralLinear r K) (hx : IsRegularElliptic (x ^ n)) :
    ∃ p : kpTraceScalarClasses K n r c × kpTracePowerClasses K n r,
      kpTraceClassOfParameter p = ConjClasses.mk (scalar a * x ^ n) := by
  let q : kpTraceScalarClasses K n r c := ⟨QuotientGroup.mk a, a, ha, rfl⟩
  have he : QuotientGroup.mk a = (QuotientGroup.mk q.rep : Kˣ ⧸ (powMonoidHom (α := Kˣ) n).range) :=
    q.mk_rep.symm
  obtain ⟨u, hu⟩ := QuotientGroup.eq_iff_div_mem.mp he
  change u ^ n = a / q.rep at hu
  have hc : Commute (scalar u) x := Matrix.GeneralLinearGroup.scalar_commute _ _
  have hu' : (scalar u * x) ^ n = scalar (a / q.rep) * x ^ n := by
    rw [hc.mul_pow, ← map_pow, hu]
  have hreg : IsRegularElliptic ((scalar u * x) ^ n) := by
    rw [hu']
    exact isRegularElliptic_center_mul hx (scalarToCenter (a / q.rep))
  refine ⟨(q, ⟨_, scalar u * x, hreg, rfl⟩), ?_⟩
  change ConjClasses.mk (scalar q.rep * (scalar u * x) ^ n) = _
  rw [hu', ← mul_assoc, ← map_mul, mul_div_cancel]

theorem kpTracePowerClasses.card_roots [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
    (C : kpTracePowerClasses K n r) :
    Nat.card {D : ConjClasses (GeneralLinear r K) // ∃ y : GeneralLinear r K,
      ConjClasses.mk y = D ∧ ConjClasses.mk (y ^ n) = C.val} = n := by
  obtain ⟨x, hx, he⟩ := C.property
  rw [← he]
  simp only [ConjClasses.mk_eq_mk_iff_isConj]
  exact card_powerClassFiber hζ x hx

end Classes

/-- Conjugacy classes with a regular elliptic representative having good rational lift. -/
def kpTraceGoodClasses {K : Type*} [Field K] [NumberField K] {r : ℕ} {E : Type*} [Group E]
    (p : E →* AdelicGL K r) (σ : RationalGL K r →* E) :=
  {C : ConjClasses (GeneralLinear r K) // ∃ g : GeneralLinear r K,
    IsRegularElliptic g ∧ IsGoodCoverElement p (σ g) ∧ ConjClasses.mk g = C}

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

namespace WeilHilbertSymbol

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "P" => kpNumberFieldAdelicProjection D₀
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D₀)

/-- Parametrize the good regular elliptic rational classes by a scalar coset
and an ordinary class of regular elliptic powers. -/
def kpTraceClassEquiv (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ), ρ v (typeASteinbergDefect α a b) =
      (kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hgood : KPGoodRegularSupportStatement) (hr : 0 < r) (σ : RationalGL K r →* E)
    (hσ : ∀ g, P (σ g) = AdelicGL.rational K r g) :
    kpTraceScalarClasses K n r c × kpTracePowerClasses K n r ≃ kpTraceGoodClasses P σ := by
  have hcrit (g : GeneralLinear r K) (hg : IsRegularElliptic g) :
      IsGoodCoverElement P (σ g) ↔ ∃ (a : kpTraceCentralScalars Kˣ n r c) (x : GeneralLinear r K),
        g = scalar a.val * x ^ n ∧ IsRegularElliptic (x ^ n) := by
    rw [good_rational_iff_central_mul_pow hζ c hc ρ hJ s hs hcoeff hgood hr σ hσ g hg,
      kpTraceRationalCentralScalars_eq hζ c hc ρ hJ s hs hcoeff hr σ hσ]
  have hmem (p : kpTraceScalarClasses K n r c × kpTracePowerClasses K n r) :
      ∃ g : GeneralLinear r K, IsRegularElliptic g ∧ IsGoodCoverElement P (σ g) ∧
        ConjClasses.mk g = kpTraceClassOfParameter p := by
    obtain ⟨x, hx, he⟩ := p.2.property
    have hg : IsRegularElliptic (scalar p.1.rep * x ^ n) :=
      isRegularElliptic_center_mul hx (scalarToCenter p.1.rep)
    refine ⟨_, hg, (hcrit _ hg).mpr ⟨⟨_, p.1.rep_mem⟩, x, rfl, hx⟩, ?_⟩
    rw [kpTraceClassOfParameter, ← he, kpTraceClassTranslate_mk]
  refine Equiv.ofBijective (fun p => ⟨_, hmem p⟩) ⟨?_, ?_⟩
  · intro p q hpq
    exact kpTraceClassOfParameter_injective (congrArg Subtype.val hpq)
  · intro C
    obtain ⟨g, hg, hγ, he⟩ := C.property
    obtain ⟨a, x, hax, hx⟩ := (hcrit g hg).mp hγ
    obtain ⟨p, hp⟩ := exists_kpTraceClassOfParameter a.property x hx
    exact ⟨p, Subtype.ext (hp.trans (hax ▸ he : ConjClasses.mk (scalar a.val * x ^ n) = C.val))⟩

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
