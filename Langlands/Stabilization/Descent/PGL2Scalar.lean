import Langlands.Stabilization.Descent.PGL2Product

/-! # The scalar fibre in the extension from PGL₂ to GL₂ -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Matrix MeasureTheory

namespace PGL2Involution

variable (k : Type) [Field k] [CharZero k]

def atField (r : ℚˣ) : kˣ := Units.map (algebraMap ℚ k).toMonoidHom r

def lift (r : ℚˣ) : GL2 k := GeneralLinearGroup.scalar (Fin 2) (atField k r) * M k

/-- The standard integral compact in matrix coordinates. -/
def integralAt (p : Primes) (g : GL2 (FieldAt p)) : Prop :=
  (∀ i j, ‖g.val i j‖ ≤ 1) ∧ ∀ i j, ‖g.inv i j‖ ≤ 1

/-- One positive representative per scalar sign pair, subject to the
outside level test. -/
abbrev Lifts (S : Finset Primes) :=
  {r : ℚˣ // 0 < (r : ℚ) ∧ ∀ p : Primes, p ∉ S → ‖(atField (FieldAt p) r).val‖ = 1}

section Local

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
  {smooth : (GL2 K → ℝ) → Prop} (h : LocalGerm K smooth) (m : Measures K)

/-- The scalar integrand before integrating over the idèle class coordinates. -/
def row (c : Kˣ) : ℝ :=
  letI := borel (Q K)
  ∫ q : Q K, (tests h m).1
    (GeneralLinearGroup.scalar (Fin 2) c * (q.out⁻¹ * M K * q.out)) ∂m.ν

/-- Translation of a local piece of the scalar integral by a rational lift. -/
def piece (U : Set Kˣ) (r : ℚˣ) : ℝ :=
  letI := borel Kˣ
  ∫ c in U, row h m (c * atField K r) ∂m.dc

end Local

variable {S : Finset Primes} (h : PGL2GermStatement) (m : ProductMeasures S)

/-- Fundamental domain with positive real part and finite unit components.
The omitted unit groups outside S have mass one. -/
def fibreTerm (r : Lifts S) : ℝ :=
  piece h.1.2 m.real {c | 0 < c.val} r.val *
    ∏ p : ↥S, piece (h.2 p.val.val).2 (m.padic p) {c | ‖c.val‖ = 1} r.val

def fibreIntegral : ℝ := ∑' r, fibreTerm h m r

end PGL2Involution

open PGL2Involution

/-- Unfolding the sign stabilizer costs one factor of two, globally. -/
def PGL2ScalarStatement : Prop :=
  PGL2InvolutionStatement →
  (∀ g : GL2 ℚ, Stable ℚ (epsilon ℚ) (ProjGenLinGroup.mk g) ↔
    ∃! r : ℚˣ, 0 < (r : ℚ) ∧ IsConj (lift ℚ r) g) ∧
  (∀ r s : ℚˣ, IsConj (lift ℚ r) (lift ℚ s) ↔ r = s ∨ r = -s) ∧
  (∀ (k : Type) [Field k] [CharZero k] (r : ℚˣ),
    Subgroup.centralizer ({lift k r} : Set (GL2 k)) = upstairs k) ∧
  (∀ (p : Primes) (r : ℚˣ), (∃ g, integralAt p (g⁻¹ * lift (FieldAt p) r * g)) ↔
    ‖(atField (FieldAt p) r).val‖ = 1) ∧
  (∀ (S : Finset Primes) (c : ∀ p : ↥S, (FieldAt p.val)ˣ),
    ∃! r : Lifts S, ∀ p : ↥S, ‖(atField (FieldAt p.val) r.val).val‖ = ‖(c p).val‖) ∧
  ∀ (h : PGL2GermStatement) {S : Finset Primes} (m : ProductMeasures S),
    (∀ c, row h.1.2 m.real (-c) = row h.1.2 m.real c) ∧
    (∀ p : ↥S, ∀ c, row (h.2 p.val.val).2 (m.padic p) (-c) =
      row (h.2 p.val.val).2 (m.padic p) c) ∧
    (∀ r, 0 ≤ fibreTerm h m r) ∧
    HasSum (fibreTerm h m) (unfolded h m / 2) ∧ fibreIntegral h m = unfolded h m / 2

end Langlands.Stabilization.Descent
