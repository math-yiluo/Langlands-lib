import Langlands.Stabilization.Global.LocalTraceInterpolation
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupCharactersProof
import Langlands.BaseChange.TwistedCharacter.LinearIndependence

/-! # Prescribing essential lifted traces on averaged local tests -/

noncomputable section
set_option autoImplicit false

open Langlands.FiniteRep Langlands.FiniteRep.VirtualCharacter
  Langlands.FiniteRep.CharacterCompleteness
open Langlands.TraceFormula.Ordinary.WeightedCharacter
open scoped Classical ComplexConjugate

namespace Langlands.Stabilization.Global

universe i b w z y

namespace EssentialBlock

variable (B : EssentialBlock)

/-- Cut a detecting character down to the central translates of a single
conjugacy class and normalize its value at the chosen lift. -/
private theorem detector (r : ↥B.selected) :
    ∃ f : B.E → ℂ, (∀ x y, f (y * x * y⁻¹) = f x) ∧
      f ∈ centralCovariantFunctions B.Z.subtype B.χ ∧
      ∀ s : ↥B.selected, f s.val = if s = r then 1 else 0 := by
  obtain ⟨a, ha⟩ := RGroup.exists_trace_ne_zero B.central (B.essential r.val r.property)
  let P (x : B.E) := ∃ z : B.Z, IsConj r.val (z.val * x)
  let f (x : B.E) := if P x then RGroup.trace a x / RGroup.trace a r.val else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y
    have hc (z : B.Z) : IsConj (z.val * x) (z.val * (y * x * y⁻¹)) := by
      refine isConj_iff.mpr ⟨y, ?_⟩
      rw [← mul_assoc y, Subgroup.mem_center_iff.mp (B.central z.property) y]
      simp only [mul_assoc]
    have hp : P (y * x * y⁻¹) ↔ P x :=
      ⟨fun ⟨z, h⟩ => ⟨z, h.trans (hc z).symm⟩, fun ⟨z, h⟩ => ⟨z, h.trans (hc z)⟩⟩
    have hx : IsConj x (y * x * y⁻¹) := isConj_iff.mpr ⟨y, rfl⟩
    simp only [f, hp, RGroup.trace_conjugate a hx]
  · intro w x
    have hp : P (w.val * x) ↔ P x := by
      constructor
      · rintro ⟨z,h⟩
        exact ⟨z * w, by simpa only [Subgroup.coe_mul, mul_assoc] using h⟩
      · rintro ⟨z,h⟩
        exact ⟨z * w⁻¹, by simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc,
          inv_mul_cancel_left] using h⟩
    simp only [f, Subgroup.subtype_apply, hp, RGroup.trace_translate, mul_ite, mul_zero,
      mul_div_assoc]
  · intro s
    by_cases hs : s = r
    · subst s
      have hp : P r.val := ⟨1, by rw [Subgroup.coe_one, one_mul]⟩
      simp only [f, hp, ite_true, div_self ha]
    · have hp : ¬ P s.val := by
        rintro ⟨z,h⟩
        exact hs (Subtype.ext (B.distinct _ r.property _ s.property z h).symm)
      simp only [f, hp, hs, ite_false]

/-- Only the coefficients on labels of the specified central character
survive in the irreducible expansion. -/
private theorem expand (f : B.E → ℂ) (hf : ∀ x y, f (y * x * y⁻¹) = f x)
    (hz : f ∈ centralCovariantFunctions B.Z.subtype B.χ) (x : B.E) :
    ∑ a : B.Label, RGroup.trace a x * pairing (character a.val.val) f = f x := by
  have := finite_irreducibleClass (G := B.E)
  let := Fintype.ofFinite (IrreducibleClass B.E)
  have he := congrFun (eq_sum_pairing_smul f hf) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
  refine Eq.trans ?_ he.symm
  refine Fintype.sum_of_injective (fun a : B.Label => a.val) Subtype.val_injective _ _ ?_ ?_
  · intro a ha
    have h : pairing (character a.val) f = 0 := by
      by_contra hn
      have hc := hasScalarCharacter_of_pairing_ne_zero B.Z.subtype
        (fun z => B.central z.property) B.χ f hz a hn
      exact ha ⟨⟨a, hc⟩, rfl⟩
    rw [h, zero_mul]
  · intro a
    exact mul_comm _ _

private theorem indicator (r : ↥B.selected) :
    ∃ d : B.Label → ℂ, ∀ s : ↥B.selected,
      ∑ a, RGroup.trace a s.val⁻¹ * d a = if s = r then 1 else 0 := by
  obtain ⟨f, hf, hz, he⟩ := B.detector r
  refine ⟨fun a => conj (pairing (character a.val.val) f), fun s => ?_⟩
  have h := congrArg (conj : ℂ → ℂ) ((B.expand f hf hz s.val).trans (he s))
  simpa only [map_sum, map_mul, RGroup.trace_inv, apply_ite (conj : ℂ → ℂ),
    map_one, map_zero] using h

theorem interpolate (c : ↥B.selected → ℂ) :
    ∃ d : B.Label → ℂ, ∀ s : ↥B.selected, ∑ a, RGroup.trace a s.val⁻¹ * d a = c s := by
  choose d hd using B.indicator
  refine ⟨fun a => ∑ r, d r a * c r, fun s => ?_⟩
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end EssentialBlock

theorem localTraceInterpolation : LocalTraceInterpolationStatement.{i,b,w,z,y} := by
  refine ⟨EssentialBlock.interpolate, ?_⟩
  intro H _ _ _ _ _ _ I A M Q T hT c
  let := M.measurable
  let := M.borel
  let := M.haar
  choose d hd using fun b => (A.block b).interpolate (fun r => c (A.orbit ⟨b,r⟩))
  obtain ⟨f, hf⟩ := BaseChange.exists_twistedDistribution_test_values M.vol (MulEquiv.refl H)
    (BaseChange.exists_compact_openSubgroup_symm_mem (MulEquiv.refl H) continuous_id
      1 Nat.one_pos (fun _ => rfl))
    (fun a => (A.π a).representation) A.adm A.irr A.disjoint (fun _ => 1)
    (fun _ _ => rfl) (fun _ => Function.injective_id) (fun a => d a.1 a.2)
  have hraw (j : Σ b, ↥(A.block b).selected) : A.raw M j f = c (A.orbit j) := by
    rcases j with ⟨b,r⟩
    refine Eq.trans ?_ (hd b r)
    refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
    have h := BaseChange.twistedDistribution_one M.vol (A.π ⟨b,a⟩).representation (A.adm ⟨b,a⟩)
    exact (congrArg (fun D => D f) h.symm).trans (hf ⟨b,a⟩)
  obtain ⟨h, ht⟩ := hT f
  refine ⟨⟨A.average f, h⟩, fun i => ?_⟩
  have hn : (Fintype.card A.Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [ht, hraw, A.belongs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn]

end Langlands.Stabilization.Global
