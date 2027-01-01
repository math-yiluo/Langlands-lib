import Langlands.Stabilization.Descent.PGL2Germ

/-! # A factorizable positive test and the common regular limit -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Matrix MeasureTheory Filter
open scoped Topology

namespace PGL2Involution

section Local

variable (k : Type) [NontriviallyNormedField k]

/-- Haar measure on scalars and the measure on the neutral quotient. -/
structure Measures where
  dc : @Measure kˣ (borel kˣ)
  ν : @Measure (Q k) (borel (Q k))
  haar : letI := borel kˣ; dc.IsHaarMeasure
  positive : letI := borel (Q k); ν.IsOpenPosMeasure
  finite : letI := borel (Q k); IsFiniteMeasureOnCompacts ν
  quotient :
    letI := borel (GL2 k)
    letI := borel (upstairs k)
    letI := borel (Q k)
    letI : BorelSpace (GL2 k) := ⟨rfl⟩
    letI : BorelSpace (upstairs k) := ⟨rfl⟩
    letI : BorelSpace (Q k) := ⟨rfl⟩
    ∃ (dg : Measure (GL2 k)) (dt : Measure (upstairs k)),
      dg.IsHaarMeasure ∧ dg.IsMulRightInvariant ∧ dt.IsHaarMeasure ∧
      ∃ _ : dt.IsMulRightInvariant, QuotientIntegration.IsCompatible (upstairs k) dg dt ν

variable {k} {smooth : (GL2 k → ℝ) → Prop} (h : LocalGerm k smooth) (m : Measures k)

/-- Retain all three witnesses of the same local existence assertion. -/
def tests : (GL2 k → ℝ) × (PGL2 k → ℝ) × (k → ℝ) :=
  letI := borel kˣ
  letI := borel (Q k)
  letI := m.haar
  letI := m.positive
  letI := m.finite
  let w := h m.dc m.ν
  (w.choose, w.choose_spec.choose, w.choose_spec.choose_spec.choose)

/-- Scalar integration of the orbital integrals of the actual lift. -/
def scalarIntegral : ℝ :=
  letI := borel kˣ
  letI := borel (Q k)
  ∫ c, ∫ q : Q k, (tests h m).1
    (GeneralLinearGroup.scalar (Fin 2) c * (q.out⁻¹ * M k * q.out)) ∂m.ν ∂m.dc

/-- The neutral orbital integral at the involution. -/
def neutralIntegral : ℝ :=
  letI := borel (Q k)
  ∫ q : Q k, (tests h m).2.1 (ProjGenLinGroup.mk (q.out⁻¹ * M k * q.out)) ∂m.ν

end Local

abbrev Primes := Nat.Primes

scoped instance primeFact (p : Primes) : Fact p.val.Prime := ⟨p.property⟩

abbrev FieldAt (p : Primes) := ℚ_[p.val]

variable (S : Finset Primes)

/-- Coordinates at infinity and at the selected finite places. -/
abbrev Chart := ℝ × (∀ p : ↥S, FieldAt p.val)

structure ProductMeasures where
  real : Measures ℝ
  padic : ∀ p : ↥S, Measures (FieldAt p.val)

variable {S} (h : PGL2GermStatement) (m : ProductMeasures S)

/-- Evaluation on the split component before the global rational index. -/
def orbital : ℝ :=
  neutralIntegral h.1.2 m.real * ∏ p : ↥S, neutralIntegral (h.2 p.val.val).2 (m.padic p)

def unfolded : ℝ :=
  scalarIntegral h.1.2 m.real * ∏ p : ↥S, scalarIntegral (h.2 p.val.val).2 (m.padic p)

/-- Product of the local discriminant-normalized orbital integrals. -/
def regular (t : Chart S) : ℝ :=
  (rootD ℝ t.1 * (tests h.1.2 m.real).2.2 t.1) *
    ∏ p : ↥S, rootD (FieldAt p.val) (t.2 p) *
      (tests (h.2 p.val.val).2 (m.padic p)).2.2 (t.2 p)

end PGL2Involution

open PGL2Involution

/-- The equality is measured before the rational scalar stabilizer acts. -/
def PGL2ProductStatement : Prop :=
  ∀ (h : PGL2GermStatement) (S : Finset Primes), (⟨2, Nat.prime_two⟩ : Primes) ∈ S →
    Nonempty (ProductMeasures S) ∧
    ∀ m : ProductMeasures S,
      0 < orbital h m ∧ unfolded h m = orbital h m ∧
      (‖(2 : ℝ)‖ * ∏ p : ↥S, ‖(2 : FieldAt p.val)‖) = 1 ∧
      regular h m 0 = orbital h m ∧ Tendsto (regular h m) (𝓝 0) (𝓝 (orbital h m))

end Langlands.Stabilization.Descent
