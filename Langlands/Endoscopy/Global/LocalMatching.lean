import Langlands.Endoscopy.Global.LocalOrbital
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # Matching rows for ordinary transfer on local components -/

noncomputable section

open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F] {v : Place F}
variable {A B : LocalTestData v}

namespace LocalTestData

/-- Rational conjugacy in the component of the given point. -/
def Conjugate (p q : A.Index) : Prop :=
  ∃ t : A.Reg p.1, (⟨p.1, t⟩ : A.Index) = q ∧
    ∃ x : (A.C p.1).points, x⁻¹ * p.2.val * x = t.val

theorem Conjugate.refl (p : A.Index) : Conjugate p p := ⟨p.2, rfl, 1, by simp⟩

theorem Conjugate.symm {p q : A.Index} (h : Conjugate p q) : Conjugate q p := by
  obtain ⟨t, rfl, x, hx⟩ := h
  refine ⟨p.2, rfl, x⁻¹, ?_⟩
  change (x⁻¹)⁻¹ * t.val * x⁻¹ = _
  rw [← hx]
  group

theorem Conjugate.trans {p q r : A.Index} (h : Conjugate p q) (k : Conjugate q r) :
    Conjugate p r := by
  obtain ⟨t, rfl, x, hx⟩ := h
  obtain ⟨s, rfl, y, hy⟩ := k
  refine ⟨s, rfl, x * y, ?_⟩
  change y⁻¹ * t.val * y = s.val at hy
  rw [← hy, ← hx]
  group

/-- Haar measures with transport and integrability for all chosen local tests. -/
structure OrbitalInputs (A : LocalTestData v) where
  measures : A.Measures
  coherent : measures.Coherent
  converges : measures.Converges

namespace OrbitalInputs

variable (a : A.OrbitalInputs)

abbrev tests := a.measures.tests a.converges

abbrev orbital (p : A.Index) := a.measures.normalized a.converges p

abbrev classical (p : A.Index) := a.measures.classical a.converges p

theorem orbital_conj {p q : A.Index} (h : Conjugate p q) : a.orbital q = a.orbital p := by
  obtain ⟨t, rfl, x, hx⟩ := h
  have hw : A.weight p.1 t = A.weight p.1 p.2 := by
    have he := Stabilization.Geometric.weylDiscriminant_conj (A.C p.1).reductive x⁻¹ p.2.val
    rw [inv_inv, hx] at he
    have hu : Units.mk0 _ (Stabilization.Geometric.weylDiscriminant_ne_zero
        (A.C p.1).reductive t.val) = Units.mk0 _
          (Stabilization.Geometric.weylDiscriminant_ne_zero (A.C p.1).reductive p.2.val) :=
      Units.ext he
    simp only [weight, hu]
  unfold orbital Measures.normalized
  rw [a.measures.classical_conj a.converges a.coherent (s := p.2) (t := t) x hx]
  simp only [hw]

end OrbitalInputs

/-- The finite transversals used in the one-component stable orbital quotient. -/
structure StableInputs (B : LocalTestData v) extends B.OrbitalInputs where
  single : Subsingleton B.I
  R : ∀ i (s : B.Reg i), Representatives i s

namespace StableInputs

variable (b : B.StableInputs)

abbrev tests := b.measures.stableTests b.converges b.R

abbrev orbital (q : B.Index) := b.measures.stable b.converges (b.R q.1 q.2)

abbrev classical (q : B.Index) := b.measures.stableClassical b.converges (b.R q.1 q.2)

end StableInputs
end LocalTestData

open LocalTestData

/-- The strongly `G`-regular rows and their matching locus. A row can have no image. -/
structure LocalLocus (A B : LocalTestData v) where
  regular : Set B.Index
  image : B.Index → A.Index → Prop

namespace LocalLocus

variable (L : LocalLocus A B)

/-- One source point in each matching rational class, keeping all component labels. -/
structure Classes (q : L.regular) where
  reps : Finset A.Index
  in_image : ∀ p ∈ reps, L.image q.val p
  covers : ∀ p, L.image q.val p → ∃ r ∈ reps, Conjugate r p
  unique : ∀ r ∈ reps, ∀ s ∈ reps, Conjugate r s → r = s

/-- A factor in normalized orbital coordinates, extended by zero on nonmatching pairs. -/
structure Factors where
  Δ : L.regular → A.Index → ℂ
  support : ∀ q p, Δ q p ≠ 0 ↔ L.image q.val p
  invariant : ∀ q p r, Conjugate p r → Δ q p = Δ q r

variable {L} (d : L.Factors) (a : A.OrbitalInputs) (b : B.StableInputs)
  (R : ∀ q, L.Classes q)

/-- The row sum with normalized orbital integrals. -/
def sum (q : L.regular) (S : L.Classes q) : A.Test →ₗ[ℂ] ℂ :=
  ∑ p ∈ S.reps, d.Δ q p • a.orbital p

theorem sum_independent (q : L.regular) (S T : L.Classes q) :
    sum d a q S = sum d a q T := by
  have cover := fun p hp => T.covers _ (S.in_image p hp)
  choose r hr he using cover
  apply Finset.sum_bij r hr
  · intro p hp u hu e
    apply S.unique p hp u hu
    have h := he p hp
    rw [e] at h
    exact h.symm.trans (he u hu)
  · intro t ht
    obtain ⟨p, hp, h⟩ := S.covers _ (T.in_image t ht)
    exact ⟨p, hp, T.unique _ (hr p hp) _ ht ((he p hp).trans h)⟩
  · intro p hp
    rw [d.invariant q _ _ (he p hp), a.orbital_conj (he p hp)]

/-- Finite source coefficients for the transfer quotient construction. -/
def matching : Matching a.tests b.tests where
  regular := L.regular
  coeff q := ∑ p ∈ (R q).reps, Finsupp.single p (d.Δ q p)

theorem row_eq_sum (q : L.regular) : (matching d a b R).row q = sum d a q (R q) := by
  change Finsupp.linearCombination ℂ a.orbital
    (∑ p ∈ (R q).reps, Finsupp.single p (d.Δ q p)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ => Finsupp.linearCombination_single _ _ _

/-- Include the discriminant ratio when using classical orbital integrals. -/
def Factors.full (q : L.regular) (p : A.Index) : ℂ :=
  d.Δ q p * (A.weight p.1 p.2 : ℂ) / (B.weight q.val.1 q.val.2 : ℂ)

/-- The usual classical identity for the fixed quotient measures. -/
def ClassicalMatch (f : A.Test) (g : B.Test) : Prop :=
  ∀ q : L.regular, b.classical q.val g =
    ∑ p ∈ (R q).reps, d.full q p * a.classical p f

theorem row_classical (q : L.regular) (f : A.Test) :
    (matching d a b R).row q f = (B.weight q.val.1 q.val.2 : ℂ) *
      ∑ p ∈ (R q).reps, d.full q p * a.classical p f := by
  rw [row_eq_sum]
  change sum d a q (R q) f = _
  rw [sum, LinearMap.sum_apply, Finset.mul_sum]
  have hn := Complex.ofReal_ne_zero.mpr (B.weight_pos q.val.1 q.val.2).ne'
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, OrbitalInputs.orbital, Measures.normalized_apply,
    Factors.full, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hn]

theorem classicalMatch_iff (f : A.Test) (g : B.Test) :
    ClassicalMatch d a b R f g ↔ ∀ q : L.regular,
      b.orbital q.val g = (matching d a b R).row q f := by
  apply forall_congr'
  intro q
  rw [row_classical]
  change _ ↔ (B.weight q.val.1 q.val.2 : ℂ) * b.classical q.val g = _
  exact (mul_right_inj' (Complex.ofReal_ne_zero.mpr (B.weight_pos q.val.1 q.val.2).ne')).symm

theorem empty_row (q : L.regular) (h : ∀ p, ¬ L.image q.val p) :
    (matching d a b R).row q = 0 := by
  have he : (R q).reps = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
    h p ((R q).in_image p hp)
  rw [row_eq_sum, sum, he, Finset.sum_empty]
  rfl

end LocalLocus
end Langlands.Endoscopy.Global
