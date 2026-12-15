import Langlands.BaseChange.Unitary.SimilitudeFibreRationalApproximation
import Langlands.BaseChange.Unitary.SimilitudeAdelicNormFibreCountProof
import Langlands.BaseChange.Unitary.SimilitudeAdelicClassInvariance
import Langlands.TraceFormula.SingleOrbitGeometricTrace

/-! Rational approximation by cancelling the cocentre obstruction. -/
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical CompactlySupported ENNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types true
set_option backward.isDefEq.respectTransparency true

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H
local notation "θ" => (normOneAut k τ).toMonoidHom
local notation "baseFibre[" g ", " x "]" => IsSimilitudeAdelicStableClass (k := k) g (x : X)
local notation "upperFibre[" g ", " y "]" => IsSimilitudeAdelicNormClass (k := k) j τ l g (y : Y)

private theorem representative_of_positive_count {Z : Type} [Group Z] {Γ : Subgroup Z}
    {t : Z →* Z} {x : Z} {m : ℕ} (hm : 0 < m)
    (h : Nonempty (SimilitudeRationalLifts Γ t x ≃ Fin m)) :
    ∃ r ∈ Γ, IsTwistedConjugate ⊤ t x r := by
  obtain ⟨e⟩ := h
  obtain ⟨r, _⟩ := Quotient.exists_rep (e.symm ⟨0, hm⟩)
  exact ⟨r.val, r.property⟩

private theorem both_even_of_nontrivial {A : Type} [Group A]
    (ho : Nat.card A = Nat.gcd (Nat.gcd 2 n) l) {b : A} (hb : b ≠ 1) :
    2 ∣ n ∧ 2 ∣ l := by
  have hd : Nat.card A ∣ 2 := by rw [ho]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exact (hb ((Nat.card_eq_one_iff_unique.mp h).1.elim _ _)).elim
  have he := h.symm.trans ho
  rw [he]
  exact ⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _), Nat.gcd_dvd_right _ _⟩

private theorem sameAway_of_conjugate {y z : Y} (h : IsTwistedConjugate ⊤ θ y z) :
    SimilitudeSameAwayFromStabilizer D y z := by
  obtain ⟨c, _, hc⟩ := h
  intro v _
  refine ⟨atPlace k H v c.val, Subgroup.mem_top _, ?_⟩
  have hv := congrArg (fun q : Y => atPlace k H v q.val) hc
  change atPlace k H v (c.val⁻¹ * y.val * AdelicGroupPoints.map k H H (τ).asIso.hom c.val) =
    atPlace k H v z.val at hv
  simpa only [_root_.map_mul, _root_.map_inv, atPlace_map] using hv

section Fibre

variable {K P : Type} [Field K] [NumberField K] [Field P] [NumberField P]
  [Algebra k K] [Algebra K P] [Algebra M P] [Algebra k P]
  [IsScalarTower k K P] [IsScalarTower k M P] [IsQuadraticExtension K P]
  [FiniteDimensional k K] [FiniteDimensional K P]
  {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
  {C : SimilitudeRegularCentralizerFields D K P g}
  {a : SimilitudeNormCohomologyMaps k K P M n l}
  (q : SimilitudeFibreObstruction D K P g C a)

omit [IsScalarTower k M P] [IsQuadraticExtension K P] in
include q in
private theorem cancel_obstruction (y : Y) (hy : upperFibre[g, y]) :
    ∃ (z : Y) (hz : upperFibre[g, z]),
      q.obstruction (Quotient.mk _ ⟨z, hz⟩) = 1 ∧
      SimilitudeSameAwayFromStabilizer D y z ∧ (y = z ∨ (2 ∣ n ∧ 2 ∣ l)) := by
  let c : SimilitudeTwistedAdelicClasses D g := Quotient.mk _ ⟨y, hy⟩
  by_cases hb : q.obstruction c = 1
  · exact ⟨y, hy, hb, fun _ _ => ⟨1, Subgroup.mem_top _, twistedConj_one _ _⟩, Or.inl rfl⟩
  have he := both_even_of_nontrivial a.upperKernelOrder hb
  obtain ⟨e, heq, hv⟩ := q.stabilizerVariation he.1 he.2 (q.obstruction c)⁻¹
  obtain ⟨z, hz, _, h, haway, _⟩ := hv y hy
  refine ⟨z, hz, ?_, haway, Or.inr he⟩
  rw [← h, heq]
  exact inv_mul_cancel _

omit [IsScalarTower k M P] [IsQuadraticExtension K P] in
include q in
private theorem rational_in_fibre (y : Y) (hy : upperFibre[g, y]) :
    ∃ r : RationalGroupPoints k H, upperFibre[g, rationalNormOne k H r] ∧
      SimilitudeSameAwayFromStabilizer D y (rationalNormOne k H r) ∧
      (IsTwistedConjugate ⊤ θ y (rationalNormOne k H r) ∨ (2 ∣ n ∧ 2 ∣ l)) := by
  obtain ⟨z, hz, h1, haway, hcase⟩ := cancel_obstruction D q y hy
  have hl := q.upstairsLifts z hz
  rw [ite_eq_left h1] at hl
  let := a.finiteKernel
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := representative_of_positive_count Nat.card_pos hl
  have ht : (τ) ^ l = 1 := by
    rw [← unitGaloisAutHom_apply, ← _root_.map_pow, D.cyclic.pow_eq_one, _root_.map_one]
  refine ⟨r, isSimilitudeAdelicNormClass_of_twistedConjugate j τ l ht g hz hr,
    fun v hv => (haway v hv).trans (sameAway_of_conjugate D hr v hv), ?_⟩
  rcases hcase with rfl | he
  · exact Or.inl hr
  · exact Or.inr he

end Fibre

/-- The order of the obstruction group determines whether a local change
can be necessary. The localization kernel always contains the identity. -/
theorem similitudeFibreRationalApproximation : SimilitudeFibreRationalApproximation D := by
  intro g hg
  obtain ⟨_, h⟩ := (similitudeAdelicNormFibreCount D).2 g hg
  refine h.elim fun K h => h.elim fun P h => h.elim fun fK h => h.elim fun fP h =>
    h.elim fun nK h => h.elim fun nP h => h.elim fun aK h => h.elim fun aKP h =>
    h.elim fun aMP h => h.elim fun aP h => h.elim fun tK h => h.elim fun tM h =>
    h.elim fun hq h => h.elim fun fk h => h.elim fun fp h => h.elim fun C h =>
    h.elim fun a h => h.2.elim fun q => ?_
  refine ⟨?_, rational_in_fibre D q⟩
  intro x hx
  let := a.finiteKernel
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := representative_of_positive_count Nat.card_pos (q.downstairsLifts x hx)
  exact ⟨r, isSimilitudeAdelicStableClass_of_conjugate g hx hr, hr⟩

end Langlands.BaseChange.Unitary
