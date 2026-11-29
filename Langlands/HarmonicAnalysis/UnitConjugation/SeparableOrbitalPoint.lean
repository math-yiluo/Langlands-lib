import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitalMeasure
import Mathlib.FieldTheory.Separable
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.Polynomial

/-! # Closed conjugacy orbits for elements with separable annihilating polynomial -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function Polynomial QuotientIntegration Set _root_.Topology
open scoped Topology

universe u v

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]

private def powerDifference (y x : A) : ℕ → A
  | 0 => 0
  | n + 1 => y * powerDifference y x n + x ^ n

private theorem mul_powerDifference_sub (y x : A) (n : ℕ) :
    y * powerDifference y x n - powerDifference y x n * x = y ^ n - x ^ n := by
  induction n with
  | zero => simp [powerDifference]
  | succ n ih =>
    calc
      _ = y * (y * powerDifference y x n - powerDifference y x n * x) +
          y * x ^ n - x ^ n * x := by rw [powerDifference]; noncomm_ring
      _ = _ := by rw [ih, pow_succ' y, pow_succ x]; noncomm_ring

private theorem powerDifference_self (x : A) (n : ℕ) :
    powerDifference x x n = n • x ^ (n - 1) := by
  induction n with
  | zero => simp [powerDifference]
  | succ n ih =>
    cases n with
    | zero => simp [powerDifference]
    | succ n =>
      rw [powerDifference, ih, mul_smul_comm]
      simp only [Nat.add_sub_cancel, ← pow_succ', add_nsmul, one_nsmul]

private def polynomialDifference (p : F[X]) (y x : A) : A :=
  p.sum fun n c => c • powerDifference y x n

private theorem polynomialDifference_add (p q : F[X]) (y x : A) :
    polynomialDifference (p + q) y x =
      polynomialDifference p y x + polynomialDifference q y x :=
  Polynomial.sum_add_index _ _ _ (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

private theorem polynomialDifference_monomial (n : ℕ) (c : F) (y x : A) :
    polynomialDifference (monomial n c) y x = c • powerDifference y x n :=
  sum_monomial_index c (fun j a => a • powerDifference y x j) (zero_smul _ _)

private theorem mul_polynomialDifference_sub (p : F[X]) (y x : A) :
    y * polynomialDifference p y x - polynomialDifference p y x * x =
      aeval y p - aeval x p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [polynomialDifference_add, map_add, map_add]
    linear_combination (norm := noncomm_ring) hp + hq
  | monomial n c =>
    rw [polynomialDifference_monomial, mul_smul_comm, smul_mul_assoc, ← smul_sub,
      mul_powerDifference_sub, smul_sub, aeval_monomial, aeval_monomial]
    simp only [Algebra.smul_def]

private theorem polynomialDifference_self (p : F[X]) (x : A) :
    polynomialDifference p x x = aeval x p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [polynomialDifference_add, map_add, map_add, hp, hq]
  | monomial n c =>
    rw [polynomialDifference_monomial, powerDifference_self, derivative_monomial, aeval_monomial]
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul, Algebra.smul_def]

private theorem isUnit_aeval_derivative (p : F[X]) (hp : p.Separable) {x : A}
    (hx : aeval x p = 0) : IsUnit (aeval x p.derivative) := by
  obtain ⟨a, b, h⟩ := (separable_def' p).1 hp
  have hb : aeval x b * aeval x p.derivative = 1 := by
    simpa [hx] using congrArg (aeval x) h
  have hb' : aeval x p.derivative * aeval x b = 1 := by
    simpa only [← map_mul, mul_comm p.derivative b] using hb
  exact ⟨⟨_, _, hb', hb⟩, rfl⟩

private theorem orbitalPoint_injective (x : A) : Injective (orbitalPoint x) := by
  intro a b
  induction a, b using Quotient.inductionOn₂ with
  | h g h =>
    intro heq
    change (g⁻¹ : Aˣ).val * x * g.val = (h⁻¹ : Aˣ).val * x * h.val at heq
    apply Quotient.sound
    change QuotientGroup.rightRel (conjugationCentralizer x) g h
    rw [QuotientGroup.rightRel_apply, mem_conjugationCentralizer_iff]
    calc
      _ = h.val * ((g⁻¹ : Aˣ).val * x * g.val) * (g⁻¹ : Aˣ).val := by
        simp only [Units.val_mul]
        simp [mul_assoc]
      _ = _ := by rw [heq]; simp [mul_assoc]

private theorem orbitalPoint_mul (x : A) (g h : Aˣ) :
    orbitalPoint x (leftQuotientMap (conjugationCentralizer x) (g * h)) =
      (h⁻¹ : Aˣ).val * orbitalPoint x (leftQuotientMap (conjugationCentralizer x) g) * h.val := by
  simp only [orbitalPoint_mk, mul_inv_rev, Units.val_mul, mul_assoc]

private def inverseConjugation (g : Aˣ) : A →ₐ[F] A where
  toRingHom := ((MulSemiringAction.toRingAut (ConjAct Aˣ) A) (ConjAct.toConjAct g⁻¹)).toRingHom
  commutes' c := by
    change (g⁻¹ : Aˣ).val * algebraMap F A c * g.val = algebraMap F A c
    rw [← Algebra.commutes c (g⁻¹ : Aˣ).val, mul_assoc, Units.inv_mul, mul_one]

private theorem aeval_orbitalPoint (p : F[X]) (x : A) (hx : aeval x p = 0)
    (q : LeftQuotient (conjugationCentralizer x)) : aeval (orbitalPoint x q) p = 0 := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep q
  change aeval (inverseConjugation (F := F) g x) p = 0
  rw [aeval_algHom_apply, hx, map_zero]

section Topology

variable [TopologicalSpace A] [T2Space A] [IsTopologicalRing A] [IsOpenUnits A]

omit [T2Space A] in
private theorem exists_localConjugator (p : F[X]) (hp : p.Separable) (x : A)
    (hx : aeval x p = 0) :
    ∃ (U : Set A), IsOpen U ∧ x ∈ U ∧ ∃ s : U → Aˣ, Continuous s ∧
      ∀ y : U, aeval (y : A) p = 0 → ((s y)⁻¹ : Aˣ).val * x * (s y).val = (y : A) := by
  have hpow (n : ℕ) : Continuous fun y : A => powerDifference y x n := by
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact (continuous_id.mul ih).add continuous_const
  have hcont : Continuous fun y : A => polynomialDifference p y x := by
    unfold polynomialDifference Polynomial.sum
    apply continuous_finsetSum _
    intro n _
    simp only [Algebra.smul_def]
    exact continuous_const.mul (hpow n)
  let U := {y : A | IsUnit (polynomialDifference p y x)}
  have hU : IsOpen U := by
    change IsOpen ((fun y => polynomialDifference p y x) ⁻¹' range (Units.val : Aˣ → A))
    exact IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.preimage hcont
  have hxU : x ∈ U := by
    change IsUnit (polynomialDifference p x x)
    rw [polynomialDifference_self]
    exact isUnit_aeval_derivative p hp hx
  let d (y : U) : Aˣ := y.property.unit
  have hd : ∀ y : U, (d y : A) = polynomialDifference p (y : A) x := fun y => y.property.unit_spec
  have hdc : Continuous d := by
    apply IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.continuous_iff.mpr
    rw [show Units.val ∘ d = (fun y => polynomialDifference p y x) ∘ Subtype.val from funext hd]
    exact hcont.comp continuous_subtype_val
  refine ⟨U, hU, hxU, fun y => (d y)⁻¹, continuous_inv.comp hdc, ?_⟩
  intro y hy
  have h := mul_polynomialDifference_sub p (y : A) x
  rw [hx, hy, sub_zero, sub_eq_zero, ← hd y] at h
  change (((d y)⁻¹)⁻¹ : Aˣ).val * x * ((d y)⁻¹ : Aˣ).val = (y : A)
  rw [inv_inv, ← h, mul_assoc, Units.mul_inv, mul_one]

private theorem isClosed_range_orbitalPoint (p : F[X]) (hp : p.Separable) (x : A)
    (hx : aeval x p = 0) : IsClosed (range (orbitalPoint x)) := by
  let Z := {y : A | aeval y p = 0}
  have hZ : IsClosed Z := isClosed_eq p.continuous_aeval continuous_const
  have hsub : range (orbitalPoint x) ⊆ Z := by
    rintro _ ⟨q, rfl⟩
    exact aeval_orbitalPoint p x hx q
  rw [← closure_subset_iff_isClosed]
  intro z hz
  have hzZ := closure_minimal hsub hZ hz
  obtain ⟨U, hU, hzU, s, _, hs⟩ := exists_localConjugator p hp z hzZ
  obtain ⟨_, hyU, q, rfl⟩ := (mem_closure_iff_nhds.mp hz) U (hU.mem_nhds hzU)
  obtain ⟨g, rfl⟩ := Quotient.exists_rep q
  let y := orbitalPoint x (leftQuotientMap (conjugationCentralizer x) g)
  let t := s ⟨y, hyU⟩
  have ht : (t⁻¹ : Aˣ).val * z * t.val = y :=
    hs ⟨y, hyU⟩ (aeval_orbitalPoint p x hx (leftQuotientMap (conjugationCentralizer x) g))
  refine ⟨leftQuotientMap (conjugationCentralizer x) (g * t⁻¹), ?_⟩
  rw [orbitalPoint_mul, inv_inv, ← show y = orbitalPoint x _ from rfl, ← ht]
  calc
    _ = (t.val * (t⁻¹ : Aˣ).val) * z * (t.val * (t⁻¹ : Aˣ).val) := by
      simp only [mul_assoc]
    _ = _ := by simp

/-- Elements with a separable annihilating polynomial have closed embedded orbits. -/
def SeparableOrbitalPointStatement (F : Type u) [Field F] (A : Type v)
    [Ring A] [Algebra F A] [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
    [IsOpenUnits A] : Prop :=
  ∀ (p : F[X]), p.Separable → ∀ x : A, aeval x p = 0 → IsClosedEmbedding (orbitalPoint x)

theorem isClosedEmbedding_orbitalPoint_of_separable : SeparableOrbitalPointStatement F A := by
  intro p hp x hx
  let R := range (orbitalPoint x)
  let e : LeftQuotient (conjugationCentralizer x) ≃ R :=
    Equiv.ofInjective _ (orbitalPoint_injective x)
  have hcont : Continuous e.symm := by
    refine continuous_iff_continuousAt.mpr fun a => ?_
    obtain ⟨q, hq⟩ := a.property
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    have haz : aeval (a : A) p = 0 := hq ▸ aeval_orbitalPoint p x hx _
    obtain ⟨U, hU, haU, s, hcs, hs⟩ := exists_localConjugator p hp a.val haz
    let V : Set R := Subtype.val ⁻¹' U
    have hV : IsOpen V := hU.preimage continuous_subtype_val
    have hc : ContinuousOn e.symm V := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      let z (b : V) : U := ⟨b.val.val, b.property⟩
      have hz : Continuous z := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      have heq : V.domRestrict e.symm = fun b => leftQuotientMap (conjugationCentralizer x)
          (g * s (z b)) := by
        funext b
        apply e.injective
        apply Subtype.ext
        rw [Set.domRestrict_apply, Equiv.apply_symm_apply]
        change b.val.val = orbitalPoint x
          (leftQuotientMap (conjugationCentralizer x) (g * s (z b)))
        rw [orbitalPoint_mul, leftQuotientMap_apply, hq]
        obtain ⟨q', hq'⟩ := b.val.property
        exact (hs (z b) (hq' ▸ aeval_orbitalPoint p x hx q')).symm
      rw [heq]
      exact (leftQuotient_isOpenQuotientMap (conjugationCentralizer x)).continuous.comp
        (continuous_const.mul (hcs.comp hz))
    exact (hc a haU).continuousAt (hV.mem_nhds haU)
  let E : LeftQuotient (conjugationCentralizer x) ≃ₜ R :=
    ⟨e, (continuous_orbitalPoint x).subtype_mk _, hcont⟩
  exact ⟨IsEmbedding.subtypeVal.comp E.isEmbedding, isClosed_range_orbitalPoint p hp x hx⟩

end Topology

end Langlands.HarmonicAnalysis.UnitConjugation
